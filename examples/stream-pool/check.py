"""Semantic mutations and positive variants of the pool."""
from functools import partial
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import pool_fixture

SRC = (HERE / "stream.rs").read_text()
extract = partial(pool_fixture.extract, suite="Stream")
verify = partial(pool_fixture.verify, suite="Stream")


def change(a, b):
    if SRC.count(a) != 1:
        raise ValueError(a)
    return SRC.replace(a, b)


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
