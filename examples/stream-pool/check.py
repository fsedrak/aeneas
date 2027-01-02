"""Compile each case through rustc and Charon before testing native lowering."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from llbc_fixture import renumber

ROOT = HERE.parents[1]
LEAN = ROOT / "backends/lean"
MOD = Path("Aeneas/Concurrent")
BIN = ROOT / "src/_build/default/main.exe"
SRC = (HERE / "stream.rs").read_text()


def run(folder, *cmd, error=None, env=None):
    result = subprocess.run(cmd, cwd=folder, env=env, timeout=120, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if error is None and result.returncode == 0:
        return
    if error and result.returncode and error in result.stdout:
        return
    raise RuntimeError(f"{folder.name}: {cmd} expected {error!r}\n{result.stdout}")


def change(a, b):
    if SRC.count(a) != 1:
        raise ValueError(a)
    return SRC.replace(a, b)


def extract(base, name, src, reject=False):
    path = base / name
    dest = path / MOD
    dest.mkdir(parents=True)
    (path / "stream.rs").write_text(src)
    run(path, "charon", "rustc", "--preset=aeneas", "--no-dedup-serialized-ast",
        "--dest-file=input.llbc", "--", "--crate-type", "lib", "--edition", "2021", "stream.rs")
    if name == "renumber":
        renumber(path / "input.llbc")
    run(path, BIN, "-backend", "lean", "-concurrent-pool", "input.llbc", "-dest", dest,
        error="LLBC" if reject else None)
    if reject:
        if list(dest.glob("*.lean")):
            raise RuntimeError("Rejected crate produced output")
        print("Rejected", name)
        return
    run(path, "diff", "-u", LEAN / MOD / "StreamProgram.lean", dest / "StreamProgram.lean")
    if name != "bad_process":
        run(path, "diff", "-u", LEAN / MOD / "StreamProcess.lean", dest / "StreamProcess.lean")
    print("Extracted", name)
    return path


def verify(path, negative=False):
    # Use the generated modules, never a cached copy of either.
    lib = LEAN / ".lake/build/lib/lean"
    for pattern in ("Aeneas.*", "Aeneas/*", "Aeneas/Concurrent/*"):
        for item in lib.glob(pattern):
            out = path / item.relative_to(lib)
            if not item.name.startswith("Stream") and not out.exists():
                out.symlink_to(item)
    env = dict(os.environ, LEAN_PATH=str(path) + os.pathsep + os.environ["LEAN_PATH"])
    proof = MOD / "StreamEndToEnd.lean"
    (path / proof).write_bytes((LEAN / proof).read_bytes())
    for name in ("StreamProcess", "StreamProgram", "StreamEndToEnd"):
        file = MOD / (name + ".lean")
        fail = negative and file == proof
        run(path, "lean", "-DwarningAsError=true", "-o", file.with_suffix(".olean"), file,
            env=env, error="unsolved goals" if fail else None)
    print("Changed worker broke correspondence" if negative else "Verified regenerated Lean modules")


def check(base):
    cases = {
        "original": SRC,
        "renumber": SRC,
        "renamed": SRC.replace("ready", "slot").replace("pool", "monitor").replace("handles", "threads"),
        "alias": change("let local = pool.clone();", "let reference = &pool; let local = reference.clone();"),
        "reverse_eq": change("s.0.len() == capacity", "capacity == s.0.len()"),
        "eager": change("s.0.is_empty() && !s.1", "!s.1 & s.0.is_empty()"),
        "copy": change("let result = process(job);", "let x = job; let result = process(x);"),
    }
    for name, src in cases.items():
        extract(base, name, src)
    for name, a, b in [
        ("missing_capacity", "assert!(capacity > 0);", ""),
        ("missing_workers", "assert!(workers > 0);", ""),
        ("wrong_width", "0..workers", "0..capacity"),
        ("wrong_capacity", "send(&pool, capacity", "send(&pool, workers"),
        ("wrong_full", "s.0.len() == capacity", "s.0.len() != capacity"),
        ("wrong_closed", "&& !s.1", "&& s.1"),
        ("no_close_check", "s.0.is_empty() && !s.1", "s.0.is_empty()"),
        ("lifo", "pop_front()", "pop_back()"),
        ("front_send", "push_back(job)", "push_front(job)"),
        ("duplicate_send", "ready.0.push_back(job);", "ready.0.push_back(job); ready.0.push_back(job);"),
        ("missing_send_wake", "push_back(job);\n    pool.1.notify_all();", "push_back(job);"),
        ("missing_take_wake", "pop_front();\n    pool.1.notify_all();", "pop_front();"),
        ("missing_close_wake", "true;\n    pool.1.notify_all();", "true;"),
        ("wrong_signal", "true;\n    pool.1.notify_all();", "true; pool.1.notify_one();"),
        ("no_seal", "guard.1 = true", "guard.1 = false"),
        ("extra_receive", "let result = process(job);", "let _ = receive(&pool); let result = process(job);"),
        ("cached_receive", "while let Some(job) = receive(&pool)", "let first = receive(&pool); while let Some(job) = first"),
        ("skip_process", "let result = process(job);", "let result = job;"),
        ("duplicate_finish", ".2.push(result);", ".2.push(result); pool.0.lock().unwrap().2.push(result);"),
        ("no_close", "close(&pool);", ""),
        ("early_close", "for job in jobs {", "close(&pool); for job in jobs {"),
        ("detached", "handle.join().unwrap();", "drop(handle);"),
        ("ignored_panic", "handle.join().unwrap();", "let _ = handle.join();"),
        ("stale_report", "Arc::try_unwrap(pool).unwrap().0.into_inner().unwrap().2", "Vec::new()"),
    ]:
        extract(base, name, change(a, b), reject=True)
    # All accepted variants were byte-identical, so one fresh build covers them.
    verify(base / "original")
    verify(extract(base, "bad_process", change("    job\n}\n\nfn worker", "    0\n}\n\nfn worker")), True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(folder))
