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
MODULES = ["ReplicaCore", "ReplicaIR", "ReplicaProgram", "ReplicaProof", "ReplicaEndToEnd"]


def change(old, new):
    if SRC.count(old) != 1:
        raise ValueError(old)
    return SRC.replace(old,new)


def extract(base, name, src, mode="same"):
    path = base/name
    dest = path/MOD
    dest.mkdir(parents=True)
    (path/"replica.rs").write_text(src)
    for file in ("storage.rs","runtime.rs"):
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
    run(path,"diff","-u",LEAN/MOD/"ReplicaProgram.lean",dest/"ReplicaProgram.lean")
    if mode == "same":
        run(path,"diff","-u",LEAN/MOD/"ReplicaCore.lean",dest/"ReplicaCore.lean")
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
        if name not in ("ReplicaProgram","ReplicaCore"):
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
