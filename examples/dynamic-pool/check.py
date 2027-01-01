"""Regenerate from fresh Rust crates, including layout and semantic mutations."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BACKEND = ROOT / "backends/lean"
MODULE = Path("Aeneas/Concurrent")
BIN = ROOT / "src/_build/default/main.exe"
IMPORT = ROOT / "src/concurrent/batch_source.py"
SRC = (HERE / "batch.rs").read_text()
NAMES = ("BatchRoute","BatchProgram","BatchSource")


def run(cwd, *args, error=None, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, timeout=120)
    if error is None:
        if p.returncode:
            raise RuntimeError(p.stdout)
    elif not p.returncode or error not in p.stdout:
        raise RuntimeError(f"expected {error!r}: {p.stdout}")
    return p.stdout


def change(old, new, source=SRC):
    if source.count(old) != 1:
        raise ValueError(old)
    return source.replace(old, new)


def renumber(filename):
    """Reverse temporary IDs, keeping only the return slot and argument ABI."""
    doc = json.loads(filename.read_text())
    changed = 0
    for item in doc["translated"]["fun_decls"]:
        if "Ok" not in item:
            continue
        f = item["Ok"]
        if not f["item_meta"]["is_local"] or "Structured" not in f["body"]:
            continue
        body = f["body"]["Structured"]
        table = body["locals"]
        slots = table["locals"]
        first = table["arg_count"] + 1
        if table["arg_count"] == 3:  # Leave the pure routing helper alone.
            continue
        ids = list(range(first)) + list(reversed(range(first, len(slots))))

        def rewrite(node):
            if isinstance(node, list):
                for element in node:
                    rewrite(element)
            elif isinstance(node, dict):
                for key, value in node.items():
                    if key in ("Local", "StorageLive", "StorageDead") and isinstance(value, int):
                        node[key] = ids[value]
                    else:
                        rewrite(value)

        rewrite(body["body"])
        for slot in slots:
            slot["index"] = ids[slot["index"]]
        slots.sort(key=lambda slot: slot["index"])
        changed += ids != sorted(ids)
    if changed < 3:
        raise RuntimeError("expected to renumber parent and both closures")
    filename.write_text(json.dumps(doc))


def extract(base, name, src, reject=False):
    folder = base / name
    folder.mkdir()
    crate = "batch" if name == "original" else name
    rust = crate+".rs"
    (folder / rust).write_text(src)
    run(folder, "charon", "rustc", "--preset=aeneas", "--no-dedup-serialized-ast",
        "--dest-file=input.llbc", "--", "--crate-type", "lib", "--edition", "2021", rust)
    if name == "renumbered":
        renumber(folder / "input.llbc")
    dest = folder / MODULE
    dest.mkdir(parents=True)
    run(folder, BIN, "-backend", "lean", "-concurrent-pool", "input.llbc", "-dest", dest,
        error="LLBC" if reject else None)
    if reject:
        if list(dest.glob("*.lean")):
            raise RuntimeError("unexpected output on rejection")
        print("Rejected", name)
        return
    raw = run(folder, sys.executable, "-B", IMPORT, "input.llbc")
    (dest / "BatchSource.lean").write_text(raw)
    return folder


def verify(folder, wrong_route=False):
    # Rebuild the actual dependency chain, hiding cached generated modules.
    lib = BACKEND / ".lake/build/lib/lean"
    for pattern in ("Aeneas.*","Aeneas/*","Aeneas/Concurrent/Batch.*","Aeneas/Concurrent/Channel.*"):
        for item in lib.glob(pattern):
            out = folder / item.relative_to(lib)
            if not out.exists():
                out.symlink_to(item)
    env = dict(os.environ, LEAN_PATH=str(folder)+os.pathsep+os.environ["LEAN_PATH"])
    for name in ("BatchRoute","BatchProgram","BatchProof","BatchSource"):
        file = MODULE / (name+".lean")
        if name == "BatchProof":
            (folder / file).write_bytes((BACKEND / file).read_bytes())
        fail = wrong_route and name == "BatchProof"
        run(folder, "lean", "-DwarningAsError=true", "-o", file.with_suffix(".olean"), file,
            env=env, error="unsolved goals" if fail else None)
        if fail:
            print("Rust policy mutation broke the proof")
            return
    run(folder, "lean", "-DwarningAsError=true", HERE / "Validate.lean", env=env)
    print("Proved fresh crate", folder.name)


def check(base):
    variants = {
        "original": SRC,
        "renumbered": SRC,
        "renamed": SRC.replace("queue","pending").replace("handles","threads").replace("ticket","task"),
        "aliases": change("let mut queue = jobs;", """let limit = capacity;
    let local_jobs = jobs;
    let mut queue = local_jobs;""").replace("capacity.min(queue.len())","queue.len().min(limit)"),
        "reordered": change("    let barrier = Arc::new(Barrier::new(workers));\n","").replace(
            "let mut queue = jobs;", "let barrier = Arc::new(Barrier::new(workers));\n    let mut queue = jobs;"),
        "capture_order": change("let ticket = cell.lock()", "let token = cancel; let ticket = cell.lock()").replace(
            "route(ticket, cancel, lose)", "route(ticket, token, lose)"),
        "explicit_drop": change("let ticket = cell.lock().unwrap().pop_front();",
            "let mut guard = cell.lock().unwrap(); let ticket = guard.pop_front(); drop(guard);"),
        "static": SRC.replace("0..workers","0..7usize").replace("Barrier::new(workers)","Barrier::new(7usize)").replace(
            "capacity.min","11usize.min"),
    }
    cases = []
    for name, source in variants.items():
        folder = extract(base,name,source)
        if name == "original":
            for module in NAMES:
                file = MODULE / (module+".lean")
                run(folder,"diff","-u",BACKEND/file,file)
        elif name == "static":
            if ".literal 7, .literal 11" not in (folder/MODULE/"BatchProgram.lean").read_text():
                raise RuntimeError("literal parameters lost")
        else:
            for module in ("BatchProgram.lean","BatchSource.lean"):
                run(folder,"diff","-u",BACKEND/MODULE/module,MODULE/module)
        cases.append(folder)
        print("Extracted", name)
    for name, old, new in [
        ("second_handles", "let replies =", "let handles: Vec<thread::JoinHandle<(Option<u32>,Option<u32>)>> = Vec::new(); let replies ="),
        ("wrong_width","Barrier::new(workers)","Barrier::new(capacity)"),
        ("wrong_cut","capacity.min","workers.min"),
        ("offset_range","0..workers","1..workers"),
        ("no_wait","gate.wait();","drop(gate);"),
        ("recursive_lock","let ticket =", "let _held = cell.lock().unwrap(); let ticket ="),
        ("held_at_wait","let ticket = cell.lock().unwrap().pop_front();",
         "let mut guard = cell.lock().unwrap(); let ticket = guard.pop_front();"),
        ("wrong_end","pop_front()","pop_back()"),
        ("missing_join","h.join().unwrap()","{drop(h); (None,None)}"),
        ("reverse_joins","handles.into_iter()","handles.into_iter().rev()"),
        ("twice","gate.wait();","gate.wait(); gate.wait();"),
        ("swap_outputs","(rejected, replies, remaining)","(remaining, replies, rejected)"),
        ("new_queue","let cell = shared.clone();",
         "let cell = Arc::new(Mutex::new(VecDeque::<u32>::new()));"),
    ]:
        extract(base,name,change(old,new),reject=True)
    for folder in cases:
        verify(folder)
    verify(extract(base,"mutated",change("x == cancel","x != cancel")),wrong_route=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
