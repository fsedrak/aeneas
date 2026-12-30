#!/usr/bin/env python3
"""Check extraction, Lean proof, native behavior and source-level mutations."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BACKEND = ROOT / "backends/lean"
MODULE = Path("Aeneas/Concurrent")
DRIVER = ROOT / "src/concurrent/extract.py"
SOURCE = (HERE / "direct.rs").read_text()


def run(*args, cwd=HERE, reject=None, env=None):
    p = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, env=env)
    if reject is None:
        if p.returncode:
            raise RuntimeError(p.stdout)
    elif not p.returncode or reject not in p.stdout:
        raise RuntimeError(f"expected rejection containing {reject!r}: {p.stdout}")
    return p.stdout


def extract(tmp, source, reject=None):
    rust = tmp / "direct.rs"
    rust.write_text(source)
    run(sys.executable, DRIVER, rust, "--entry", "counter", "--dest", tmp / MODULE,
        reject=reject)


def mutation_proof(tmp):
    # Shadow just the generated modules. Leave Lake's original cache untouched.
    lib = BACKEND / ".lake/build/lib/lean"
    for pattern in ("Aeneas.*", "Aeneas/*", "Aeneas/Concurrent/Joined.*"):
        for path in lib.glob(pattern):
            dst = tmp / path.relative_to(lib)
            if not dst.exists():
                dst.symlink_to(path)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(tmp) + os.pathsep + env["LEAN_PATH"]
    for name in ("Sections", "Direct"):
        run("lean", "-o", MODULE / (name + ".olean"), MODULE / (name + ".lean"),
            cwd=tmp, env=env)
    failure = run("lean", BACKEND / MODULE / "DirectProof.lean", cwd=tmp, env=env,
                  reject="unsolved goals")
    if "+ 3" not in failure or "+ 1" not in failure:
        raise RuntimeError(f"unexpected proof failure: {failure}")


def check(tmp):
    run("rustfmt", "--edition", "2021", "--check", "direct.rs")
    run("rustc", "--edition", "2021", "-D", "warnings", "--test", "direct.rs",
        "-o", tmp / "native")
    print(run(tmp / "native"))
    extract(tmp, SOURCE)
    for name in ("Sections.lean", "Direct.lean"):
        if (tmp / MODULE / name).read_bytes() != (BACKEND / MODULE / name).read_bytes():
            raise RuntimeError(f"regenerate {name} from direct.rs")
    print("Re-extraction matches both checked-in modules.")

    audit = tmp / "Audit.lean"
    audit.write_text("""import Aeneas.Concurrent.DirectProof
#print axioms direct.two_thread_counter
#print axioms direct.guard_safe
#print axioms direct.either_order
#print axioms direct.progress
#print axioms Aeneas.Concurrent.Joined.published_once
""")
    output = run("lean", audit, cwd=BACKEND)
    print(output)
    for line in output.splitlines():
        if "depends on axioms:" in line:
            axioms = line.split("[", 1)[1].rstrip("]").split(", ")
            if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(line)

    for name, change, error in [
        ("detached worker", SOURCE.replace("second.join().unwrap();", ""),
         "both successful joins"),
        ("second allocation", SOURCE.replace("let b = Arc::clone(&cell);",
                                               "let b = Arc::new(Mutex::new(0u64));"),
         "multiple mutex allocations"),
        ("constant return", SOURCE.replace("    result\n", "    2\n"),
         "unsupported concurrent LLBC"),
        ("split critical section", SOURCE.replace(
            "let mut guard = a.lock().unwrap();\n        *guard += 1;",
            "let old = *a.lock().unwrap();\n        *a.lock().unwrap() = old + 1;"),
         "unsupported concurrent LLBC"),
    ]:
        extract(tmp, change, reject=error)
        print("Rejected", name)

    inline = SOURCE.replace("let mut guard = a.lock().unwrap();\n        *guard",
                            "*a.lock().unwrap()").replace("0u64", "7u64")
    extract(tmp, inline)
    if "ok 7#u64" not in (tmp / MODULE / "Sections.lean").read_text():
        raise RuntimeError("changed initial value lost")
    print("Inline guard accepted and changed initial value preserved.")
    swapped = SOURCE.replace("first.join().unwrap();\n    second.join().unwrap();",
                             "second.join().unwrap();\n    first.join().unwrap();")
    extract(tmp, swapped)
    if "joinRightFirst := true" not in (tmp / MODULE / "Direct.lean").read_text():
        raise RuntimeError("join order lost")
    print("Reversed join order preserved.")
    extract(tmp, SOURCE.replace("*guard += 1;", "*guard += 3;", 1))
    mutation_proof(tmp)
    print("Changing just the first Rust closure to += 3 breaks the Lean proof.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
