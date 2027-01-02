"""Semantic mutations and positive variants of the pool."""
from functools import partial
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import pool_fixture

SRC = (HERE / "recovery.rs").read_text()
extract = partial(pool_fixture.extract, suite="Recovery")
verify = partial(pool_fixture.verify, suite="Recovery")


def change(a, b):
    if SRC.count(a) != 1:
        raise ValueError(a)
    return SRC.replace(a, b)


def check(base):
    for name, src in {
        "original": SRC,
        "renumber": SRC,
        "rename": SRC.replace("unique", "fresh").replace("handles", "threads").replace("seen", "ids"),
        "alias_id": change("if seen.insert(job.0)", "let id = job.0; if seen.insert(id)"),
        "alias_budget": change("for attempt in 0..=job.3", "let limit = job.3; for attempt in 0..=limit"),
        "copy_attempt": change("process(job, attempt)", "{ let i = attempt; process(job, i) }"),
        "alias_join": change("if let Ok(value) = handle.join()", "let result = handle.join(); if let Ok(value) = result"),
        "reverse_eq": change("s.0.len() == capacity", "capacity == s.0.len()"),
    }.items():
        extract(base, name, src)
    for name, a, b in [
        ("bypass", "let jobs = distinct(jobs);", ""),
        ("wrong_id", "seen.insert(job.0)", "seen.insert(job.1)"),
        ("inverted_id", "if seen.insert", "if !seen.insert"),
        ("duplicate_enqueue", "unique.push_back(job);", "unique.push_back(job); unique.push_back(job);"),
        ("seen_reset", "if seen.insert", "seen.clear(); if seen.insert"),
        ("reverse_admission", "unique.push_back(job)", "unique.push_front(job)"),
        ("skip_initial", "0..=job.3", "1..=job.3"),
        ("exclusive", "0..=job.3", "0..job.3"),
        ("wrong_limit", "0..=job.3", "0..=job.2"),
        ("fixed_attempt", "process(job, attempt)", "process(job, 0)"),
        ("wrong_attempt", "process(job, attempt)", "process(job, job.3)"),
        ("never_crash", "assert!(ok);", ""),
        ("inverted_crash", "assert!(ok);", "assert!(!ok);"),
        ("wrong_payload", "            value\n", "            job.0\n"),
        ("panic_parent", "if let Ok(value) = handle.join()", "let value = handle.join().unwrap();"),
        ("wrong_result", "Some(value)", "Some(job.0)"),
        ("wrong_counter", "Some(value), attempt", "Some(value), job.3"),
        ("lost_success", "Some(value), attempt", "None, attempt"),
        ("false_success", "None, job.3", "Some(job.1), job.3"),
        ("false_exhaustion", "None, job.3", "None, job.2"),
        ("retry_success", "return (job, Some(value), attempt);", "let _ = value;"),
        ("double_publish", ".2.push(result);", ".2.push(result); pool.0.lock().unwrap().2.push(result);"),
        ("discard_report", "pool.0.lock().unwrap().2.push(result);", "let _ = result;"),
        ("drop_join", "handle.join().unwrap();", "drop(handle);"),
        ("missing_close", "close(&pool);", ""),
        ("lost_wake", "true;\n    pool.1.notify_all();", "true;"),
        ("wrong_workers", "0..workers", "0..capacity"),
        ("wrong_capacity", "send(&pool, capacity", "send(&pool, workers"),
        ("lifo", "pop_front()", "pop_back()"),
    ]:
        extract(base, name, change(a, b), reject=True)
    verify(base / "original")
    for name, old, new in [
        ("bad_process_threshold", "attempt >= job.2", "attempt > job.2"),
        ("bad_process_payload", "job.2, job.1", "job.2, job.0"),
    ]:
        verify(extract(base, name, change(old, new)), True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(folder))
