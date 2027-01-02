"""Regenerate coordinator and worker together, then compile fresh Lean modules."""
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from pool_fixture import BIN, LEAN, MOD, run
from llbc_fixture import renumber

SRC = (HERE/"durable.rs").read_text()
MODULES = ["DurableProgram", "DurableCore", "DurableProof", "Network",
           "DurableChannel", "DurableEndToEnd"]


def change(old, new):
    if SRC.count(old) != 1:
        raise ValueError(old)
    return SRC.replace(old,new)


def extract(base, name, src, mode="same"):
    path = base/name
    dest = path/MOD
    dest.mkdir(parents=True)
    (path/"durable.rs").write_text(src)
    for file in ("transport.rs","runtime.rs"):
        (path/file).write_bytes((HERE/file).read_bytes())
    run(path,"charon","rustc","--preset=aeneas","--no-dedup-serialized-ast",
        "--dest-file=input.llbc","--","--crate-type","lib","--edition","2021","durable.rs")
    if name == "renumber":
        renumber(path/"input.llbc")
    run(path,BIN,"-backend","lean","-distributed","input.llbc","-dest",dest,
        error="LLBC" if mode == "reject" else None)
    if mode == "reject":
        if list(dest.glob("*.lean")):
            raise RuntimeError("emitted a partial program")
        print("Rejected",name)
        return
    run(path,"diff","-u",LEAN/MOD/"DurableProgram.lean",dest/"DurableProgram.lean")
    if mode == "same":
        run(path,"diff","-u",LEAN/MOD/"DurableCore.lean",dest/"DurableCore.lean")
    print("Extracted",name)
    return path


def verify(path, fail=None):
    lib = LEAN/".lake/build/lib/lean"
    for pattern in ("Aeneas.*","Aeneas/*","Aeneas/Concurrent/*"):
        for item in lib.glob(pattern):
            out = path/item.relative_to(lib)
            if item.name.split(".")[0] not in MODULES and not out.exists():
                out.symlink_to(item)
    env = dict(os.environ,LEAN_PATH=str(path)+os.pathsep+os.environ["LEAN_PATH"])
    for name in MODULES:
        file = MOD/(name+".lean")
        if name not in MODULES[:2]:
            (path/file).write_bytes((LEAN/file).read_bytes())
        run(path,"lean","-DwarningAsError=true","-o",file.with_suffix(".olean"),file,
            env=env,error=fail[1] if fail and fail[0]==name else None)
        if fail and fail[0]==name:
            print("Proof rejected",path.name)
            return
    print("Fresh end-to-end proof passed")


def check(base):
    for name,src in {
        "original":SRC,
        "renumber":SRC,
        "rename":SRC.replace("old","before").replace("next","after"),
        "copy_id":change("let old =", "let id = id; let old ="),
        "copy_decision":change("if send {","let should_send = send; if should_send {"),
        "alias":change("transmit(port, id, next);","let saved = next; transmit(port,id,saved);"),
    }.items():
        extract(base,name,src)
    for name,a,b in [
        ("worker_io","let (id, value, epoch) = request;", "std::thread::yield_now(); let (id, value, epoch) = request;"),
        ("nested_io","if (op == 0) & !present {","if (op == 0) & !present { std::thread::yield_now();"),
        ("skip_persist","persist(port, id, next);",""),
        ("old_snapshot","persist(port, id, next);","persist(port,id,old);"),
        ("stale_packet","transmit(port, id, next);","transmit(port,id,old);"),
        ("wrong_load","load(port, id)","load(port, event.1)"),
        ("wrong_write","persist(port, id, next);","persist(port,event.1,next);"),
        ("wrong_send","transmit(port, id, next);","transmit(port,event.2,next);"),
        ("invert","if send {","if !send {"),
        ("missing_guard","if send {","{"),
        ("double_write","persist(port, id, next);","persist(port,id,next); persist(port,id,next);"),
        ("duplicate_tx","transmit(port, id, next);","transmit(port,id,next); transmit(port,id,next);"),
        ("early_send","persist(port, id, next);","transmit(port,id,next); persist(port,id,next);"),
        ("send_before_store","persist(port, id, next);\n    if send {\n        transmit(port, id, next);\n    }",
         "if send {transmit(port,id,next);} persist(port,id,next);"),
        ("skip_load","load(port, id)","(false,0,0,0,false)"),
        ("double_decision","transition(old, event);","transition(old,event); let (next,send)=transition(next,event);"),
    ]:
        extract(base,name,change(a,b),"reject")
    verify(base/"original")
    for name,a,b in [
        ("stale_lease","token > generation","token >= generation"),
        ("expired_reply","now < expiry","now <= expiry"),
        ("forged_payload","data == value","data == data"),
        ("overwrite","(op == 0) & !present","op == 0"),
        ("worker_swap","    (id, value, epoch)\n","    (id, epoch, value)\n"),
    ]:
        failure = ("Network","rfl") if name=="worker_swap" else ("DurableProof","error:")
        verify(extract(base,name,change(a,b),"mutation"),failure)


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(folder))
