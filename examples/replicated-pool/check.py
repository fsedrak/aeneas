"""Regenerate voter and quorum logic together, then compile fresh Lean modules."""
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from pool_fixture import BIN, LEAN, MOD, run
from llbc_fixture import renumber

SRC = (HERE/"replica.rs").read_text()
MODULES = ["ReplicaCore", "ReplicaIR", "ReplicaProgram", "ReplicaProof", "ReplicaEndToEnd", "Driver", "Linearizable", "Timed", "Wire", "WireProof", "Transport", "RoundTrip"]


def change(old, new):
    if SRC.count(old) != 1:
        raise ValueError(old)
    return SRC.replace(old,new)


NODE = (HERE/"node.rs").read_text()
STORAGE = (HERE/"storage.rs").read_text()
WIRE = (HERE/"wire.rs").read_text()


def extract(base, name, src, mode="same", driver=NODE, storage=STORAGE):
    path = base/name
    dest = path/MOD
    dest.mkdir(parents=True)
    (path/"replica.rs").write_text(src)
    (path/"node.rs").write_text(driver)
    (base/"durable-pool").mkdir(exist_ok=True)
    for file in ("durable.rs", "transport.rs"):
        (base/"durable-pool"/file).write_bytes((HERE.parent/"durable-pool"/file).read_bytes())
    (path/"storage.rs").write_text(storage)
    (path/"wire.rs").write_text(WIRE)
    for file in ("runtime.rs",):
        (path/file).write_bytes((HERE/file).read_bytes())
    run(path,"charon","rustc","--preset=aeneas","--no-dedup-serialized-ast",
        "--dest-file=input.llbc","--","--crate-type","lib","--edition","2021","replica.rs")
    if name == "renumber":
        renumber(path/"input.llbc")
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
        codec(path, WIRE, True)
    if mode == "same":
        run(path,"diff","-u",LEAN/MOD/"ReplicaCore.lean",dest/"ReplicaCore.lean")
    print("Extracted",name)
    return path


def codec(path,src,compare=False):
    dest = path/MOD
    dest.mkdir(parents=True,exist_ok=True)
    (path/"wire.rs").write_text(src)
    run(path,"charon","rustc","--preset=aeneas","--no-dedup-serialized-ast",
        "--dest-file=wire.llbc","--","--crate-type","lib","--edition","2021","wire.rs")
    run(path,BIN,"-backend","lean","wire.llbc","-dest",dest)
    if compare:
        run(path,"diff","-u",LEAN/MOD/"Wire.lean",dest/"Wire.lean")


def verify(path, fail=None):
    lib = LEAN/".lake/build/lib/lean"
    for pattern in ("Aeneas.*","Aeneas/*","Aeneas/Concurrent/*"):
        for item in lib.glob(pattern):
            out = path/item.relative_to(lib)
            if item.name.split(".")[0] not in MODULES and not out.exists():
                out.symlink_to(item)
    env = dict(os.environ,LEAN_PATH=str(path)+os.pathsep+os.environ["LEAN_PATH"])
    for name in (["Wire","WireProof"] if fail and fail[0]=="WireProof" else MODULES):
        file = MOD/(name+".lean")
        if name not in ("ReplicaProgram","ReplicaCore","Wire"):
            (path/file).write_bytes((LEAN/file).read_bytes())
        run(path,"lean","-DwarningAsError=true","-o",file.with_suffix(".olean"),file,
            env=env,error=fail[1] if fail and fail[0]==name else None)
        if fail and fail[0]==name:
            print("Proof rejected",path.name)
            return
    print("Fresh end-to-end proof passed")


def check(base):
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
        ("tcp_drop","dispatch(l);",""),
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
    extract(base,"bypass_rpc",SRC,"reject",driver=NODE.replace("handle_rpc(&mut ctx);",""))
    extract(base,"missing_fsync",SRC,"reject",
            storage=STORAGE.replace("c.file.as_ref().unwrap().sync_all().unwrap();",""))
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
        ("skip_parent","sync_parent(c);",""),
        ("reverse_order","sync_pending(c);\n    replace_vote(c);","replace_vote(c); sync_pending(c);"),
        ("early_reply","process_vote(c);\n        send_reply(c);","send_reply(c); process_vote(c);"),
        ("wrong_gate","if valid_header(c)","if receive_reply(c)"),
    ]:
        assert a in STORAGE or a in NODE
        path=extract(base,name,SRC,"driver",NODE.replace(a,b),STORAGE.replace(a,b))
        codec(path,WIRE)
        verify(path,("Transport","error:"))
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
