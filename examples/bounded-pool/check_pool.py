"""Extract the real pool crate. Exercise accepted and rejected Rust variants in isolation."""
from pathlib import Path
import os
import sys
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BACKEND = ROOT / "backends/lean"
CONCURRENT = BACKEND / "Aeneas/Concurrent"
BIN = ROOT / "src/_build/default/main.exe"
POOL = (HERE / "pool.rs").read_text()
CORE = (HERE / "core_queue.rs").read_text()


def run(cwd, *cmd, reject=None, env=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, timeout=120)
    if reject is None:
        if proc.returncode:
            raise RuntimeError(proc.stdout)
    elif not proc.returncode or reject not in proc.stdout:
        raise RuntimeError(f"Expected failure containing {reject!r}\n{proc.stdout}")
    return proc.stdout


def change(old, new, source=POOL):
    if source.count(old) != 1:
        raise ValueError(f"Update mutation target {old}")
    return source.replace(old, new)


def extract(tmp, name, source, reject=None, core=CORE):
    case = tmp / name
    case.mkdir()
    (case / "pool.rs").write_text(source)
    (case / "core_queue.rs").write_text(core)
    run(case, "charon", "rustc", "--preset=aeneas", "--no-dedup-serialized-ast",
        "--dest-file=pool.llbc", "--", "--edition", "2021", "pool.rs")
    run(case, BIN, "-backend", "lean", "-concurrent-pool", "pool.llbc",
        "-dest", ".", reject=reject)
    if reject:
        assert not (case / "PoolProgram.lean").exists()
        print("Rejected", name)
    return case


def compare(case, module):
    run(case, "diff", "-u", CONCURRENT / module, module)


def validate(case):
    # Use the same .llbc file for the independent reader and the native pass.
    compare(case, "CoreQueue.lean")
    effects = run(case, sys.executable, "-B", ROOT / "src/concurrent/pool_source.py",
                  "pool.llbc")
    (case / "PoolSource.lean").write_text(effects)
    env = dict(os.environ, LEAN_PATH=str(case) + os.pathsep + os.environ["LEAN_PATH"])
    for name in ("PoolProgram", "PoolSource"):
        run(case, "lean", "-o", name + ".olean", name + ".lean", env=env)
    run(case, "lean", "-DwarningAsError=true", HERE / "ValidatePool.lean", env=env)
    print("Validated fresh translation for", case.name)
    return env


def reject_wrong_result(case):
    # Use a fresh generated program with the unmodified proof and verified queue.
    env = validate(case)
    proof = (CONCURRENT / "PoolCorrespondence.lean").read_text()
    (case / "Mismatch.lean").write_text(proof.replace(
        "public import Aeneas.Concurrent.PoolProgram", "public import PoolProgram"))
    run(case, "lean", "Mismatch.lean", reject="unsolved goals" if case.name == "keep_last" else "rfl", env=env)
    print("Lean rejected the old specification for", case.name)


def force_order(tmp, first):
    # This gate exists only in the runtime test. It never enters the proof input.
    src = change("for _ in 0..2 {", """let gate = Arc::new((Mutex::new(false), std::sync::Condvar::new()));
    for id in 0..2 {
        let gate = gate.clone();""")
    src = change("let job = shared.lock().unwrap().take().unwrap();", f"""
            let (flag, ready) = &*gate;
            if id != {first} {{
                drop(ready.wait_while(flag.lock().unwrap(), |done| !*done).unwrap());
            }}
            let job = shared.lock().unwrap().take().unwrap();
            *flag.lock().unwrap() = true;
            ready.notify_all();""", src)
    src = change("let r = run_pool();", f"""let r = run_pool();
    assert_eq!(r.replies[{first}], (None, Some(Job(41))));
    assert_eq!(r.replies[{1-first}], (Some(Job(42)), None));""", src)
    (tmp / "ordered.rs").write_text(src)
    run(tmp, "rustc", "--edition=2021", "-Dwarnings", "ordered.rs")
    run(tmp, "./ordered")
    print(f"Receiver {first} acquired first. Replies stayed in join order.")


def check(tmp):
    original = extract(tmp, "original", POOL)
    validate(original)
    for file in ("CoreQueue.lean", "PoolProgram.lean", "PoolSource.lean"):
        compare(original, file)
    for first in (0, 1):
        force_order(original, first)
    for name, old, new in [
        ("one_receiver", "0..2", "0..1"),
        ("third_receiver", "0..2", "0..3"),
        ("wrong_barrier", "Barrier::new(2)", "Barrier::new(3)"),
        ("missing_wait", "sync.wait();", "drop(sync);"),
        ("guard_across_wait", "let job = shared.lock().unwrap().take().unwrap();",
         "let mut guard = shared.lock().unwrap(); let job = guard.take().unwrap();"),
        ("reverse_joins", "handles.into_iter().map", "handles.into_iter().rev().map"),
        ("detach", "h.join().unwrap()", "{ drop(h); (None, None) }"),
        ("skip_close", "q.closed = true;", "q.closed = false;"),
        ("wrong_capture", "let shared = pool.clone();",
         "let shared = Arc::new(Mutex::new(Pool {queue: Queue::Empty, closed: true}));"),
        ("no_writeback", "self.queue = q;\n        slot", "drop(q);\n        slot"),
        ("lost_cleanup", "lost.disconnect()", "{ drop(lost); Queue::Empty }"),
        ("panic", "sync.wait();", "sync.wait(); panic!();"),
    ]:
        extract(tmp, name, change(old, new), reject="LLBC")
    for name, old, new, expected in [
        ("other_ticket", "q.send(Job(42))", "q.send(Job(92))", ".send 92"),
        ("other_cancel", "job.0 == 41", "job.0 == 42", ".finish 42"),
        ("drop_delivery", "deliver(out, false)", "deliver(out, true)", ".deliver true"),
        ("keep_last", "deliver(completed, true)", "deliver(completed, false)", "dropLast := false"),
    ]:
        case = extract(tmp, name, change(old, new))
        assert expected in (case / "PoolProgram.lean").read_text()
        reject_wrong_result(case)
    # Prove the compiler reads the queue from this crate rather than a cached file.
    bad = change("Queue::One(z), Some(y)", "Queue::One(y), Some(z)", CORE)
    case = extract(tmp, "bad_fifo", POOL, core=bad)
    assert (case / "CoreQueue.lean").read_bytes() != (CONCURRENT / "CoreQueue.lean").read_bytes()
    print("Detected FIFO drift in the pool crate")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        check(Path(d))
