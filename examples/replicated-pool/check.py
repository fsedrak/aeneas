"""Regenerate voter and quorum logic together, then compile fresh Lean modules."""
import json
import os
import re
import subprocess
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from pool_fixture import BIN, LEAN, MOD, run
from llbc_fixture import renumber

SRC = (HERE/"replica.rs").read_text()
MODULES = ["ReplicaCore", "ReplicaIR", "ReplicaProgram", "ReplicaProof", "ReplicaEndToEnd", "Driver", "Linearizable", "Timed", "Wire", "WireProof", "Transport", "RoundTrip", "Framing", "StreamProof", "ReplicaStream", "Adapters", "AdapterProof", "Retry", "RetryProof", "ClientRefinement", "Cli", "CliProof", "EndpointProof", "ConsoleProof", "CommandProof", "Bindings", "SinkProof", "BridgeProof", "SocketProof", "TcpProof", "Ingress", "IngressProof", "Callback", "PeerProof", "PeerInterleaving"]


def change(old, new):
    if SRC.count(old) != 1:
        raise ValueError(old)
    return SRC.replace(old,new)


NATIVE = (HERE/"native.rs").read_text()
PEER = (HERE/"peer.rs").read_text()
SERVER = (HERE/"server.rs").read_text()
TCP = (HERE/"tcp.rs").read_text()
BRIDGE = (HERE/"bridge.rs").read_text()
CLI = (HERE/"cli.rs").read_text()
RETRY = (HERE/"retry.rs").read_text()
PORT = (HERE/"port.rs").read_text()
ADAPTERS = (HERE/"adapters.rs").read_text()
NODE = (HERE/"node.rs").read_text()
STORAGE = (HERE/"storage.rs").read_text()
FRAME = (HERE/"framing.rs").read_text()
WIRE = (HERE/"wire.rs").read_text()


def native_calls(file):
    """Check direct call targets at the std boundary, independently of local IDs."""
    decls = json.loads(file.read_bytes())["translated"]["fun_decls"]

    def qualified(f):
        node = f["item_meta"]["name"]
        parts = []
        while node:
            elem = node["Untagged"]["elem"]
            if "Ident" in elem:
                parts.append(elem["Ident"][0])
            node = node["Untagged"]["parent"]
        return "::".join(reversed(parts))

    def calls(node):
        if isinstance(node, list):
            for child in node:
                yield from calls(child)
        elif isinstance(node, dict):
            if "Call" in node:
                call = node["Call"]
                kind = call.get("call", call)["func"].get("Regular", {}).get("kind", {})
                if "Fun" in kind:
                    yield qualified(decls[kind["Fun"]]["Ok"])
            for child in node.values():
                yield from calls(child)

    ms = "core::time::from_millis"
    tcp = "std::net::tcp::"
    native = "replica::native::"
    port = "replica::port::"
    expected = {
        "connect": [ms, tcp+"connect_timeout"],
        "sleep": [ms, "std::thread::functions::sleep"],
        "release": [],
    }
    for option in ("read_timeout", "write_timeout", "nodelay"):
        expected[option] = [native+"configure"]
        expected[option+"::call_once"] = ([] if option == "nodelay" else [ms]) + [tcp+"set_"+option]
    for method in ("put", "get", "close_write"):
        expected[method] = ["core::option::as_mut", port+"new", port+method, port+"failure"]
    pending = {native+k: v for k,v in expected.items()}
    for entry in decls:
        if "Ok" in entry:
            f = entry["Ok"]
            name = qualified(f)
            if name in pending:
                actual = list(calls(f["body"]))
                if actual != pending.pop(name):
                    return name
    return next(iter(pending), None)


def check_native(base):
    for name, old, new, method in [
        ("units", "sleep(Duration::from_millis", "sleep(Duration::from_secs", "sleep"),
        ("setter", "set_read_timeout", "set_write_timeout", "read_timeout::call_once"),
        ("connect_units", "&addr, Duration::from_millis", "&addr, Duration::from_secs", "connect"),
    ]:
        assert NATIVE.count(old) == 1
        extract(base, name, SRC, native=NATIVE.replace(old,new), mismatch=method)


def extract(base, name, src, mode="same", driver=NODE, storage=STORAGE, port=PORT,
            native=NATIVE, mismatch=None, peer=PEER):
    path = base/name
    dest = path/MOD
    dest.mkdir(parents=True)
    (path/"replica.rs").write_text(src)
    (path/"server.rs").write_text(SERVER)
    (path/"peer.rs").write_text(peer)
    (path/"tcp.rs").write_text(TCP)
    (path/"native.rs").write_text(native)
    (path/"bridge.rs").write_text(BRIDGE)
    (path/"cli.rs").write_text(CLI)
    (path/"retry.rs").write_text(RETRY)
    (path/"port.rs").write_text(port)
    (path/"adapters.rs").write_text(ADAPTERS)
    (path/"node.rs").write_text(driver)
    (base/"durable-pool").mkdir(exist_ok=True)
    for file in ("durable.rs", "transport.rs"):
        (base/"durable-pool"/file).write_bytes((HERE.parent/"durable-pool"/file).read_bytes())
    (path/"storage.rs").write_text(storage)
    (path/"framing.rs").write_text(FRAME)
    (path/"wire.rs").write_text(WIRE)
    for file in ("runtime.rs",):
        (path/file).write_bytes((HERE/file).read_bytes())
    run(path,"charon","rustc","--preset=aeneas","--no-dedup-serialized-ast",
        "--dest-file=input.llbc","--","--crate-type","lib","--edition","2021","replica.rs")
    if name == "renumber":
        renumber(path/"input.llbc")
    if name in ("original","renumber") or mismatch:
        bad = native_calls(path/"input.llbc")
        if mismatch and bad == "replica::native::"+mismatch:
            print("Rejected", name)
            return
        if bad or mismatch:
            raise RuntimeError(f"unexpected native call check {bad}, expected {mismatch}")
    run(path,BIN,"-backend","lean","-distributed","input.llbc","-dest",dest,
        error="LLBC" if mode == "reject" else None)
    if mode == "reject":
        if list(dest.glob("*.lean")):
            raise RuntimeError("emitted a partial program")
        print("Rejected",name)
        return
    if mode == "driver":
        return path
    run(path,"diff","-u",LEAN/MOD/"ReplicaProgram.lean",dest/"ReplicaProgram.lean")
    if name == "original":
        ingress(path,SERVER,True)
        callback(path,PEER,True)
        bindings(path,BRIDGE,True)
        codec(path, WIRE, True)
        codec(path, FRAME, True, "framing")
        codec(path, ADAPTERS, True, "adapters")
        codec(path, CLI, True, "cli")
        codec(path, RETRY, True, "retry")
    if mode == "same":
        run(path,"diff","-u",LEAN/MOD/"ReplicaCore.lean",dest/"ReplicaCore.lean")
    print("Extracted",name)
    return path


def codec(path,src,compare=False,crate="wire"):
    dest = path/MOD
    dest.mkdir(parents=True,exist_ok=True)
    rust, llbc = crate+".rs", crate+".llbc"
    (path/rust).write_text(src)
    run(path,"charon","rustc","--preset=aeneas","--no-dedup-serialized-ast",
        "--dest-file="+llbc,"--","--crate-type","lib","--edition","2021",rust)
    run(path,BIN,"-backend","lean",llbc,"-dest",dest)
    if crate == "cli":
        # The Lean pretty printer leaves a space after wrapped trait parameters.
        generated = dest/"Cli.lean"
        generated.write_text("".join(line.rstrip()+"\n" for line in generated.read_text().splitlines()))
    if compare:
        file = crate.capitalize()+".lean"
        run(path,"diff","-u",LEAN/MOD/file,dest/file)


def ingress(path,source,compare=False):
    dest = path/MOD
    dest.mkdir(parents=True,exist_ok=True)
    for name,src in [("server",source),("adapters",ADAPTERS),("framing",FRAME),("wire",WIRE)]:
        (path/(name+".rs")).write_text(src)
    (path/"ingress.rs").write_bytes((HERE/"ingress.rs").read_bytes())
    run(path,"charon","rustc","--preset=aeneas","--no-dedup-serialized-ast",
        "--dest-file=ingress.llbc","--","--crate-type","lib","--edition","2021","ingress.rs")
    run(path,BIN,"-backend","lean","ingress.llbc","-dest",dest)
    file = dest/"Ingress.lean"
    link_bindings(file,"ingress")
    if compare:
        run(path,"diff","-u",LEAN/MOD/file.name,file)


def callback(path,source,compare=False):
    dest = path/MOD
    dest.mkdir(parents=True,exist_ok=True)
    for name,src in [("peer",source),("server",SERVER),("adapters",ADAPTERS),("framing",FRAME),("wire",WIRE)]:
        (path/(name+".rs")).write_text(src)
    # Reuse the exact candidate decision from the executable. Lean also
    # checks it against the distributed backend's extraction of advance.
    advance = SRC[SRC.index("pub fn advance("):SRC.index("pub fn quorum(")]
    (path/"callback.rs").write_text((HERE/"ingress.rs").read_text()+"pub mod peer;\n"+advance)
    run(path,"charon","rustc","--preset=aeneas","--no-dedup-serialized-ast",
        "--dest-file=callback.llbc","--","--crate-type","lib","--edition","2021","callback.rs")
    run(path,BIN,"-backend","lean","callback.llbc","-dest",dest)
    file = dest/"Callback.lean"
    link_bindings(file,"callback")
    if compare:
        run(path,"diff","-u",LEAN/MOD/file.name,file)


def link_bindings(file,root="bindings"):
    # Reuse standalone cli/retry/wire declarations already imported by the proofs.
    # Preserve every adapter and core::net declaration verbatim, including impls.
    raw = file.read_text()
    modules = ("Wire","Adapters","Framing")
    if root == "bindings":
        modules = ("Cli","Retry") + modules
    header, body = raw.split("namespace "+root+"\n", 1)
    body, trailer = body.rsplit("end "+root, 1)
    if trailer.strip() or re.search(r"\b(sorry|axiom)\b", body):
        raise ValueError("incomplete binding extraction")
    blocks = re.split(r"(?m)(?=^/-- )", body.strip())
    imports = "".join("public import Aeneas.Concurrent."+m+"\n" for m in modules)
    keep = {"bindings": ("bindings::bridge::","bindings::tcp::","core::net::"),
            "ingress": ("ingress::server::",),
            "callback": ("callback::peer::","callback::advance]")}[root]
    if root == "callback":
        imports = "public import Aeneas.Concurrent.Ingress\n"
        modules += ("Server",)
        header += "open ingress\n"
    output = header.replace("public import Aeneas\n", imports)+"namespace "+root+"\n\n"
    for block in filter(None,blocks):
        label = block.splitlines()[0].split("[",1)[1]
        if label.startswith(tuple(root+"::"+m.lower()+"::" for m in modules)+("core::slice::cmp::",)):
            continue
        if not label.startswith(keep):
            raise ValueError("unexpected declaration "+label)
        output += block.rstrip()+"\n\n"
    file.write_text(output+"end "+root+"\n")


def bindings(path,source,compare=False,tcp=TCP):
    dest = path/MOD
    dest.mkdir(parents=True,exist_ok=True)
    for name,src in [("tcp",tcp),("adapters",ADAPTERS),("framing",FRAME),("bridge",source),("wire",WIRE),("retry",RETRY),("cli",CLI)]:
        (path/(name+".rs")).write_text(src)
    (path/"bindings.rs").write_bytes((HERE/"bindings.rs").read_bytes())
    run(path,"charon","rustc","--include","core::net","--preset=aeneas",
        "--no-dedup-serialized-ast","--dest-file=bindings.llbc","--",
        "--crate-type","lib","--edition","2021","bindings.rs")
    run(path,BIN,"-backend","lean","bindings.llbc","-dest",dest)
    link_bindings(dest/"Bindings.lean")
    if compare:
        run(path,"diff","-u",LEAN/MOD/"Bindings.lean",dest/"Bindings.lean")


def verify(path, fail=None):
    modules = MODULES
    if fail and fail[0] == "WireProof":
        modules = ["Wire","WireProof"]
    if fail and fail[0] == "StreamProof" and not (path/MOD/"ReplicaProgram.lean").exists():
        modules = ["Framing","StreamProof"]
    if fail and fail[0] == "AdapterProof" and not (path/MOD/"ReplicaProgram.lean").exists():
        modules = ["Adapters","AdapterProof"]
    if fail and fail[0] == "RetryProof":
        modules = ["Retry","RetryProof"]
    if fail and fail[0] == "CliProof":
        modules = ["Cli","CliProof"]
    if fail and fail[0] in ("EndpointProof","ConsoleProof","CommandProof"):
        modules = ["Cli",fail[0]]
    if fail and fail[0] in ("SinkProof","BridgeProof","TcpProof"):
        modules = ["Bindings",fail[0]]
    if fail and fail[0] == "IngressProof":
        modules = ["Ingress","IngressProof"]
    if fail and fail[0] == "PeerProof":
        modules = ["Callback","PeerProof"]
    if fail and fail[0] == "PeerInterleaving":
        modules = ["Callback","PeerProof","PeerInterleaving"]
    lib = LEAN/".lake/build/lib/lean"
    for pattern in ("Aeneas.*","Aeneas/*","Aeneas/Concurrent/*"):
        for item in lib.glob(pattern):
            out = path/item.relative_to(lib)
            if item.name.split(".")[0] not in modules and not out.exists():
                out.symlink_to(item)
    env = dict(os.environ,LEAN_PATH=str(path)+os.pathsep+os.environ["LEAN_PATH"])
    for name in modules:
        file = MOD/(name+".lean")
        if name not in ("ReplicaProgram","ReplicaCore","Wire","Framing","Adapters","Retry","Cli","Bindings","Ingress","Callback"):
            (path/file).write_bytes((LEAN/file).read_bytes())
        run(path,"lean","-DwarningAsError=true","-o",file.with_suffix(".olean"),file,
            env=env,error=fail[1] if fail and fail[0]==name else None)
        if fail and fail[0]==name:
            print("Proof rejected",path.name)
            return
    print("Fresh end-to-end proof passed")


def check_ports(base):
    for name,a,b in [
        ("failed_read_eof","self.error = Some(e);\n                Input::Failed","self.error = Some(e); Input::Eof"),
        ("failed_write_retry","self.error = Some(e);\n                Count::Failed","self.error = Some(e); Count::Interrupted"),
        ("one_byte_eof","Ok(0) => Input::Eof","Ok(1) => Input::Eof"),
        ("false_marker","c.committed = true","c.committed = false"),
        ("precommitted","committed: false","committed: true"),
        ("unchecked_commit",'assert!(ctx.committed, "snapshot publication failed");',""),
        ("ignored_barrier","let ok = c.store.directory.sync_all()","let ok = !c.store.directory.sync_all()"),
        ("ignored_write","let ok = adapters::write_all","let ok = !adapters::write_all"),
        ("close_read","Shutdown::Write","Shutdown::Read"),
        ("close_error","self.error = Some(e);\n                false","self.error = Some(e); true"),
        ("error_as_eof","Input::Eof =>","Input::Failed =>"),
        ("false_eof","c.eof = true","c.eof = false"),
        ("skip_receive","adapters::next(&mut c.port)","Input::Eof"),
    ]:
        assert STORAGE.count(a)+PORT.count(a)==1, name
        extract(base,name,SRC,"reject",storage=STORAGE.replace(a,b),port=PORT.replace(a,b))


def check_guard_trace(base):
    # These preserve the sequential output but change the shared effects.
    for name,a,b in [
        ("split_guard","let (change, prepare, pong)",
         "d.unlock(); let _ = d.lock_terms(); let (change, prepare, pong)"),
        ("duplicate_snapshot","d.snapshot()","let _ = d.snapshot(); d.snapshot()"),
    ]:
        assert PEER.count(a)==1,name
        callback(base/name,PEER.replace(a,b))
        verify(base/name,("PeerInterleaving","error:"))


def check_interleaving(base):
    # Require failure in a specific proof, not a stale import or parser error.
    src=(LEAN/MOD/"PeerInterleaving.lean").read_text()
    for name,a,b,proof in [
        ("steal_lock","(free : p.owner = none)","(free : True)","no_double_lock"),
        ("early_send","(released : canSend p i)","(released : True)","no_send_under_guard"),
        ("rollback_reply","{p with slots := Function.update p.slots i .finished}",
         "{p with live := w, slots := Function.update p.slots i .finished}","refine_step"),
        ("skip_action","live := applyAction p.live a","live := p.live","refine_step"),
        ("wrong_snapshot","(xs.foldl applyAction v).log","alloc.vec.Vec.new U8","recorded"),
        ("lose_refresh","| .touch => {v with contacts := v.contacts+1}","| .touch => v","recorded"),
    ]:
        assert src.split("theorem any_waiter")[0].count(a)==1,name
        mutant=src.replace(a,b,1)
        path=base/(name+".lean")
        path.write_text(mutant)
        start=mutant.index("theorem "+proof+" ")
        stop=mutant.find("\ntheorem ",start)
        # Match the diagnostic to a line in the target proof.
        result=subprocess.run(["lean","-DwarningAsError=true",path.name],cwd=base,
                              capture_output=True,text=True,timeout=120)
        lines=range(mutant.count("\n",0,start)+1,mutant.count("\n",0,stop)+2)
        if not result.returncode or not any(
            re.search(rf"{name}\.lean:{i}:\d+: error:",result.stdout) for i in lines
        ):
            raise RuntimeError(f"{name}: expected failure in {proof}\n{result.stdout[:1000]}")
        print("Proof rejected",name)


def check_peer(base):
    for name,a,b in [
        ("wrong_head","head[7], head[8]","head[8], head[7]"),
        ("wrong_width","len[2], len[3]","len[3], len[2]"),
        ("ignore_length","!framing::payload","framing::payload"),
        ("skip_tag","log[4] > 2","log[4] > 3"),
        ("wrong_stride","split_at(29)","split_at(28)"),
        ("admit_invalid","if admitted(c)","if !admitted(c)"),
        ("wrong_terms_peer","advance(prepare, b, h, l)","advance(prepare, b, l, h)"),
        ("no_persist","d.persist(next, accepted, log);",""),
        ("empty_proposal","d.persist(next, accepted, log)","d.persist(next, accepted, &[])"),
        ("refresh_denied","if yes {\n        d.contact","if !yes {\n        d.contact"),
        ("lose_snapshot","yes && prepare","yes && !prepare"),
        ("false_ping","(h, l, pong)","(h, l, true)"),
        ("keep_lock","d.unlock();",""),
        ("ack_bit","if yes { 1 } else { 0 }","if yes { 0 } else { 1 }"),
        ("no_echo","encode_reply(c.request,","encode_reply(c.log,"),
        ("false_success","ctx.sent","true"),
    ]:
        assert PEER.count(a)==1,name
        callback(base/name,PEER.replace(a,b))
        verify(base/name,("PeerProof","error:"))


def check_peer_bindings(base):
    for name,a,b in [
        ("swapped_persist","unwrap().disk, h, l, log)","unwrap().disk, l, h, log)"),
        ("persist_alias","unwrap().disk, h, l, log)","unwrap().disk, h, h, log)"),
        ("persist_empty","unwrap().disk, h, l, log)","unwrap().disk, h, l, &[])"),
        ("discard_save","crate::storage::save(&mut self.guard.as_mut().unwrap().disk, h, l, log)","()"),
        ("no_unlock","drop(self.guard.take());",""),
        ("no_snapshot","self.guard.as_ref().unwrap().disk.log().to_vec()","Vec::new()"),
        ("no_contact","self.guard.as_mut().unwrap().contact = Instant::now()","()"),
        ("bypass_shutdown","crate::port::Port::new(self.stream.as_mut().unwrap()).close_write()","true"),
    ]:
        assert NODE.count(a)==1,name
        extract(base,name,SRC,"reject",driver=NODE.replace(a,b))


def check_listener(base):
    for name,a,b in [
        ("server_units","set_write_timeout(Some(Duration::from_millis(ms)))",
         "set_write_timeout(Some(Duration::from_secs(ms)))"),
        ("server_setter","set_read_timeout(Some(Duration::from_millis(ms)))",
         "set_write_timeout(Some(Duration::from_millis(ms)))"),
        ("no_handler","serve(s, local, &cfg, sender)","drop((s, local, cfg, sender))"),
        ("no_accept","self.listener.accept().ok().map(|pair| pair.0)","None"),
        ("no_forward","server::serve(&mut connection, cluster);","drop((connection, cluster));"),
    ]:
        assert NODE.count(a) == 1, a
        extract(base,name,SRC,"reject",driver=NODE.replace(a,b))


def check_server(base):
    for name,a,b in [
        ("accept_error","pending.is_some()","pending.is_none()"),
        ("lost_socket","l.io.spawn(socket)","l.pending = Some(socket)"),
        ("server_read","read_timeout(200)","read_timeout(201)"),
        ("server_write","write_timeout(200)","write_timeout(0)"),
        ("server_nagle","nodelay(true)","nodelay(false)"),
        ("server_setup","!s.read_timeout","s.read_timeout"),
        ("server_limit","1900557","1900558"),
        ("server_partial","_ => return false","_ => return route(s, &bytes, identity)"),
        ("server_overflow","!framing::feed","framing::feed"),
        ("server_opcode","op > 12","op > 13"),
        ("server_key","s.client(op, id, v)","s.client(op, v, id)"),
        ("server_identity","framing::request(bytes, identity)","framing::request(bytes, bytes)"),
        ("server_body","s.peer(bytes, head, len, log)","s.peer(bytes, head, log, len)"),
    ]:
        assert SERVER.count(a)==1,name
        ingress(base/name,SERVER.replace(a,b))
        verify(base/name,("IngressProof","error:"))


def check_tcp(base):
    for name,a,b in [
        ("connect_budget","addr, 2000","addr, 2001"),
        ("read_budget","read_timeout(5000)","read_timeout(5001)"),
        ("write_budget","write_timeout(5000)","write_timeout(0)"),
        ("swap_options","read_timeout(5000)","write_timeout(5000)"),
        ("nagle","nodelay(true)","nodelay(false)"),
        ("ignore_connect","!self.0.connect","self.0.connect"),
        ("skip_release","self.0.release();",""),
        ("send_failure","!adapters::transmit","adapters::transmit"),
        ("tcp_overflow","&chunk, 256","&chunk, 257"),
        ("tcp_partial","_ => return None","_ => return Some(buf)"),
        ("tcp_no_eof","Input::Eof => return Some(buf)","Input::Eof => return None"),
        ("backoff_ms","sleep(60)","sleep(6)"),
    ]:
        assert TCP.count(a)==1,name
        bindings(base/name,BRIDGE,tcp=TCP.replace(a,b))
        verify(base/name,("TcpProof","error:"))
    assert BRIDGE.count("if peer == 2") == 1
    bindings(base/"early_pause",BRIDGE.replace("if peer == 2","if peer == 1"))
    verify(base/"early_pause",("TcpProof","error:"))


def check_bridge(base):
    for name,a,b in [
        ("ipv4_endian","(a.bits as u32).to_be_bytes()","(a.bits as u32).to_le_bytes()"),
        ("ipv6_endian","a.bits.to_be_bytes()","a.bits.to_le_bytes()"),
        ("drop_scope","a.scope,","0,"),
        ("zero_port","a.port,\n            0,","0,\n            0,"),
        ("packet_key","wire::client(op, k, v)","wire::client(op, v, k)"),
        ("reply_key","cli::response(&bytes, op, k)","cli::response(&bytes, op, v)"),
        ("fixed_route","cli::route(g, peer)","cli::route(g, 0)"),
        ("miss_as_absent","_ => retry::Reply::Pending","_ => retry::Reply::Absent"),
        ("drop_group","self.group = Some(g)","self.group = None"),
        ("wrong_winner","cli::Completed::Stored(i, x)","cli::Completed::Stored(i, k)"),
        ("once_key","rpc(&mut self.io, a, op, k, v)","rpc(&mut self.io, a, op, v, k)"),
        ("sink_replace","self.push(b)","self.push(0)"),
        ("sink_twice","self.push(b)","self.push(b); self.push(b)"),
        ("hide_error","(code, bytes, driver.io)","(0, bytes, driver.io)"),
    ]:
        assert BRIDGE.count(a)==1, name
        bindings(base/name,BRIDGE.replace(a,b))
        target = "SinkProof" if name.startswith("sink_") else "BridgeProof"
        verify(base/name,(target,"error:"))


def check_commands(base):
    for name,a,b in [
        ("ipv4_range","n > 255","n > 256"),
        ("ipv4_order","[a, b, c, d]","[a, c, b, d]"),
        ("ipv6_gap","double(s)",'strip(s, b":")'),
        ("ipv6_shift","right: (r << 16)","right: (r << 15)"),
        ("scope_id","small(u, 93)","small(u, 94)"),
        ("port_range","port > 65535","port > 65536"),
        ("peer_reuse","same(a, c)","same(a, b)"),
        ("peer_index","1 => Some(g.1)","1 => Some(g.0)"),
        ("retry_dispatch","return Some(Plan::Retry(g, k, v))","return Some(Plan::Retry(g, k, None))"),
        ("status_dispatch","Plan::Once(a, 10","Plan::Once(a, 11"),
        ("print_digit","48 + (n % 10)","49 + (n % 10)"),
        ("print_generation","field(out, g as u64)","field(out, v as u64)"),
        ("print_exit","return 3;","return 2;"),
        ("invoke_retry","d.retry(g, k, v)","d.retry(g, k, None)"),
        ("invoke_failure","None => 1,\n        Some(Plan::Once","None => 0,\n        Some(Plan::Once"),
        ("invoke_row","Response::Found(i, x, t, f)","Response::Found(i, x, t, !f)"),
        ("print_stored",'b"STORED"','b"STORE"'),
    ]:
        assert CLI.count(a)==1, name
        codec(base/name,CLI.replace(a,b),crate="cli")
        target="ConsoleProof" if name.startswith("print_") else "EndpointProof"
        if name.startswith("invoke_"):
            target="CommandProof"
        verify(base/name,(target,"error:"))


def check_cli(base):
    for name,a,b in [
        ("wrong_arity","argc == 5","argc == 6"),
        ("wrong_retry","Get(true, key)","Get(false, key)"),
        ("wrong_packet","(11, id, v)","(12, id, v)"),
        ("decimal_base","* 10","* 11"),
        ("wrap32","n > 4294967295","n > 4294967296"),
        ("wrap64","v > 18446744073709551615","v > 18446744073709551616"),
        ("wrong_key","id != key","id == key"),
        ("wrong_kind","if op == 12","if op == 11"),
        ("bad_limit","s.len() > 256","s.len() > 257"),
        ("bad_status","last > high","last < high"),
        ("bad_lf",r'b"true\n"',r'b"true"'),
        ("empty_number","if seen &&","if !seen &&"),
    ]:
        assert CLI.count(a)==1, name
        codec(base/name,CLI.replace(a,b),crate="cli")
        verify(base/name,("CliProof","error:"))


def check_retry(base):
    for name,a,b in [
        ("wrong_id","id != key","id == key"),
        ("false_absence","if submit.is_none()","if submit.is_some()"),
        ("discard_winner","Stored(id, v)","Stored(id, 0)"),
        ("false_done","Row(id, v, generation, done)","Row(id, v, generation, true)"),
        ("skip_peer","1 => 2","1 => 0"),
        ("stuck_peer","peer = rotate(peer);","peer = 0;"),
        ("new_key","attempt(peer, key, submit)","attempt(peer, 0, submit)"),
        ("lost_value","attempt(peer, key, submit)","attempt(peer, key, None)"),
        ("early_exit","peer = rotate(peer);","return Output::Absent;"),
    ]:
        assert RETRY.count(a)==1, name
        codec(base/name,RETRY.replace(a,b),crate="retry")
        verify(base/name,("RetryProof","error:"))


def check(base):
    check_guard_trace(base)
    check_interleaving(base)
    check_peer(base)
    check_peer_bindings(base)
    check_listener(base)
    check_server(base)
    check_native(base)
    check_tcp(base)
    check_bridge(base)
    check_commands(base)
    check_cli(base)
    check_retry(base)
    check_ports(base)
    extract(base,"original",SRC)
    extract(base,"renumber",SRC)
    extract(base,"aliases",change("save(store, next, last, log);",
        "let copy = last; save(store,next,copy,log);"),"alias")
    save = "save(store, next, last, log);"
    for name,a,b in [
        ("skip",save,""),
        ("duplicate",save,save+save),
        ("swapped",save,"save(store,last,next,log);"),
        ("old_terms",save,"save(store,promised,accepted,log);"),
        ("wrong_log",save,"save(store,next,last,&[]);"),
        ("wrong_phase","advance(prepare,","advance(false,"),
        ("wrong_ballot","advance(prepare, ballot,","advance(prepare, accepted,"),
        ("wrong_terms","ballot, promised, accepted);","ballot, accepted, promised);"),
        ("forged_ack","    ack\n","    true\n"),
        ("inverse_ack","    ack\n","    !ack\n"),
    ]:
        extract(base,name,change(a,b),"reject")
    renamed = NODE.replace("loop(d:", "loop(ctx:")
    for name in ("refresh","pulse","jobs","expired","elect","clients"):
        renamed = renamed.replace(f"{name}(d)", f"{name}(ctx)")
    extract(base,"context_names",SRC,driver=renamed)
    extract(base,"unknown_effect",SRC,"reject",
            NODE.replace("clients(d);","clients(d); std::thread::yield_now();"))
    for name,a,b in [
        ("no_ping","ping(h);",""),
        ("lost_reply","commit_result(t);",""),
        ("tcp_drop","server::dispatch(l);",""),
        ("tcp_duplicate","server::dispatch(l);","server::dispatch(l); server::dispatch(l);"),
        ("tcp_invert","if server::receive_tcp(l)","if !server::receive_tcp(l)"),
        ("udp_replay","reply_udp(w);","reply_udp(w); reply_udp(w);"),
        ("no_election","elect(d);",""),
        ("no_clients","clients(d);",""),
        ("early_install","prepare_loop(r);","install(r); prepare_loop(r);"),
        ("skip_promise","if promises(r)","if accepted(r)"),
        ("swapped_rpc","accept_peer(r);","prepare_peer(r);"),
        ("unsafe_read","if read_round(q)","if serving(q)"),
    ]:
        assert NODE.count(a)==1, a
        path=extract(base,name,SRC,"driver",NODE.replace(a,b))
        verify(path,("Driver","error:"))
    extract(base,"bypass_save",SRC,"reject",storage=STORAGE.replace("    s.sync();",""))
    extract(base,"bypass_rpc",SRC,"reject",peer=PEER.replace("handle_rpc(&mut ctx);",""))
    extract(base,"missing_fsync",SRC,"reject",
            storage=STORAGE.replace("c.file.as_ref().unwrap().sync_all().is_ok()","true"))
    for name,a,b in [
        ("wrong_endian","let b1 = v1.to_be_bytes();","let b1 = v1.to_le_bytes();"),
        ("bad_length","n % 29","n % 28"),
        ("wrong_member","member & (b != 0)","!member & (b != 0)"),
        ("forged_reply","ack == 1","ack != 0"),
        ("bad_snapshot","identity & mirror","identity | mirror"),
        ("lose_log","l != last)","l == last)"),
    ]:
        assert a in WIRE
        codec(base/name,WIRE.replace(a,b,1))
        verify(base/name,("WireProof","error:"))
    for name,a,b in [
        ("skip_parent"," && sync_parent(c)",""),
        ("reverse_order","sync_pending(c) && replace_vote(c)","replace_vote(c) && sync_pending(c)"),
        ("early_reply","process_vote(c);\n        send_reply(c);","send_reply(c); process_vote(c);"),
        ("wrong_gate","if valid_header(c)","if receive_reply(c)"),
    ]:
        assert a in STORAGE or a in NODE or a in PEER
        path=extract(base,name,SRC,"driver",NODE.replace(a,b),STORAGE.replace(a,b),peer=PEER.replace(a,b))
        codec(path,WIRE)
        verify(path,("Transport","error:"))
    for name,a,b in [
        ("splice","associated(echo, sent)","associated(echo, echo)"),
        ("other_group","associated(group, identity)","associated(group, group)"),
        ("early_length","cut(tail, 4)","cut(tail, 3)"),
        ("short_reply","cut(tail, 21)","cut(tail, 20)"),
        ("trailing","== declared as usize",">= declared as usize"),
        ("drop_chunk","append(bytes, chunk);",""),
        ("wrong_echo","append(&mut bytes, sent);","append(&mut bytes, head);"),
        ("wrong_payload","append(&mut bytes, body);","append(&mut bytes, head);"),
        ("over_limit","chunk.len() > limit","chunk.len() >= limit"),
    ]:
        assert a in FRAME
        codec(base/name,FRAME.replace(a,b,1),crate="framing")
        verify(base/name,("StreamProof","error:"))
    for name,a,b in [
        ("invert_eof","if at_eof(c)","if !at_eof(c)"),
        ("invert_limit","if !add_chunk(c)","if add_chunk(c)"),
    ]:
        assert PORT.count(a) == 1
        path=extract(base,name,SRC,"driver",port=PORT.replace(a,b))
        codec(path,WIRE)
        codec(path,FRAME,crate="framing")
        verify(path,("StreamProof","error:"))
    for name,a,b in [
        ("write_zero","n == 0","n == 1"),
        ("skip_suffix","bytes = bytes.split_at(n).1;","return true;"),
        ("write_error","Count::Failed => return false","Count::Failed => return true"),
        ("lost_retry","Count::Interrupted => continue","Count::Interrupted => return false"),
        ("early_shutdown","if !write_all","if write_all"),
        ("failed_eof","other => return other","Input::Failed => return Input::Eof, other => return other"),
        ("short_datagram","count == 16","count <= 16"),
    ]:
        assert ADAPTERS.count(a) == 1
        codec(base/name,ADAPTERS.replace(a,b),crate="adapters")
        verify(base/name,("AdapterProof","error:"))
    verify(base/"original")
    for name,a,b in [
        ("minority","(a & b) | (b & c) | (a & c)","a | b | c"),
        ("old_log","new > old","new < old"),
        ("repeat_prepare","ballot > promised","ballot >= promised"),
        ("double_vote","ballot > accepted","ballot >= accepted"),
        ("no_promise","ballot == promised","ballot >= promised"),
    ]:
        verify(extract(base,name,change(a,b),"mutation"),("ReplicaIR","error:"))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(folder))
