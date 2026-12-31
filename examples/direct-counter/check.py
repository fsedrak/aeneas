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
    native = ROOT / "src/_build/default/main.exe"
    if os.environ.get("AENEAS_NATIVE"):
        rust = tmp / "direct.rs"
        rust.write_text(source)
        raw = tmp / "direct.llbc"
        run("charon", "rustc", "--preset=aeneas", "--no-dedup-serialized-ast",
            f"--dest-file={raw}", "--", "--crate-type", "lib", "--edition", "2021",
            rust.name, cwd=tmp)
        run(native, "-backend", "lean", "-concurrent", "counter", raw, "-dest",
            tmp / MODULE, cwd=tmp, reject="concurrent LLBC" if reject else None)
        if reject:
            return
        if source == SOURCE:
            places = run(sys.executable, "-B", DRIVER.with_name("places.py"), raw, "counter")
            if places != (BACKEND / MODULE / "Places.lean").read_text():
                raise RuntimeError("LLBC places or unwind edges changed")
            if (tmp / MODULE / "Witness.lean").read_bytes() != (BACKEND / MODULE / "Witness.lean").read_bytes():
                raise RuntimeError("native witness changed")
            independent = run(sys.executable, "-B", DRIVER.with_name("source.py"), raw, "counter")
            if independent != (BACKEND / MODULE / "Source.lean").read_text():
                raise RuntimeError("independent source import drift")
        return
    rust = tmp / "direct.rs"
    rust.write_text(source)
    run(sys.executable, DRIVER, rust, "--entry", "counter", "--dest", tmp / MODULE,
        reject=reject)


def compile_generated(tmp):
    # Shadow just the generated modules. Leave Lake's original cache untouched.
    lib = BACKEND / ".lake/build/lib/lean"
    for pattern in ("Aeneas.*", "Aeneas/*", "Aeneas/Concurrent/Joined.*", "Aeneas/Concurrent/Many.*",
                    "Aeneas/Concurrent/Certificate.*", "Aeneas/Concurrent/Layout.*"):
        for path in lib.glob(pattern):
            dst = tmp / path.relative_to(lib)
            if not dst.exists():
                dst.symlink_to(path)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(tmp) + os.pathsep + env["LEAN_PATH"]
    for name in ("Sections", "Direct"):
        run("lean", "-o", MODULE / (name + ".olean"), MODULE / (name + ".lean"),
            cwd=tmp, env=env)
    return env


def certify(tmp):
    """Validate one fresh extraction, with no dependency on the example theorem."""
    env = compile_generated(tmp)
    places = run(sys.executable, "-B", DRIVER.with_name("places.py"), tmp / "direct.llbc", "counter")
    (tmp / MODULE / "Places.lean").write_text(places)
    for name in ("Witness", "Places"):
        run("lean", "-o", MODULE / (name + ".olean"), MODULE / (name + ".lean"),
            cwd=tmp, env=env)
    run("lean", "-DwarningAsError=true", HERE / "Validate.lean", cwd=tmp, env=env)


def mutation_proof(tmp):
    env = compile_generated(tmp)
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
        if (tmp / MODULE / name).read_bytes().splitlines()[1:] != (BACKEND / MODULE / name).read_bytes().splitlines()[1:]:
            raise RuntimeError(f"regenerate {name} from direct.rs")
    print("Re-extraction matches both checked-in modules.")

    audit = tmp / "Audit.lean"
    audit.write_text("""import Aeneas.Concurrent.CheckedDirect
import Aeneas.Concurrent.Many
import Aeneas.Concurrent.Channel
import Aeneas.Concurrent.PoolProof
import Aeneas.Concurrent.Ownership
#print axioms direct.from_places
#print axioms direct.raw_completed
#print axioms direct.trace
#print axioms Aeneas.Concurrent.Machine.Group.all_joined
#print axioms Aeneas.Concurrent.Machine.Group.feasible
#print axioms Aeneas.Concurrent.Machine.Group.operational
#print axioms Aeneas.Concurrent.two_results
#print axioms Aeneas.Concurrent.ordered_no_cycle
#print axioms Aeneas.Concurrent.fits_spec
#print axioms Aeneas.Concurrent.QueueProof.no_duplicate
#print axioms Aeneas.Concurrent.QueueProof.example_run
#print axioms Aeneas.Concurrent.QueueProof.fifo_history
#print axioms Aeneas.Concurrent.QueueProof.sender_lost
#print axioms Aeneas.Concurrent.QueueProof.lost_after_completion
#print axioms Aeneas.Concurrent.total
#print axioms Aeneas.Concurrent.executes
#print axioms Aeneas.Concurrent.Machine.mutation
#print axioms Aeneas.Concurrent.QueueProof.authentic
#print axioms direct.checked_counter
#print axioms direct.completed
#print axioms Aeneas.Concurrent.independent_counts
#print axioms Aeneas.Concurrent.order_matters
#print axioms Aeneas.Concurrent.Pool.no_invented_reply
#print axioms Aeneas.Concurrent.Many.counter
#print axioms Aeneas.Concurrent.Pool.conserved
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
    if os.environ.get("AENEAS_NATIVE"):
        for name, body in [
                ("unchecked wrap", "*guard = (*guard).wrapping_add(1);"),
                ("panic", 'panic!("hidden");'),
                ("recursive lock", "let _again = a.lock().unwrap(); *guard += 1;")]:
            extract(tmp, SOURCE.replace("*guard += 1;", body, 1), reject="concurrent LLBC")
            print("Rejected", name)
        many = SOURCE.replace("    first.join()", """    let c = Arc::clone(&cell);
    let third = thread::spawn(move || {
        let mut guard = c.lock().unwrap();
        *guard += 1;
    });
    third.join().unwrap();
    first.join()""")
        extract(tmp, many)
        if "joins := [2, 0, 1]" not in (tmp / MODULE / "Direct.lean").read_text():
            raise RuntimeError("three-worker order lost")
        if "def worker2" not in (tmp / MODULE / "Sections.lean").read_text():
            raise RuntimeError("third worker lost")
        env = compile_generated(tmp)
        run("lean", HERE / "Three.lean", cwd=tmp, env=env)
        print("Three static workers extracted and proved.")
        extract(tmp, SOURCE.replace("cell", "shared_total").replace("guard", "held"))
        (tmp / "implementation.rs").write_text(SOURCE)
        extract(tmp, 'include!("implementation.rs");')
        extract(tmp, SOURCE.replace("use std::thread;", """
mod thread {
    pub fn spawn(f: impl FnOnce() + Send + 'static) -> std::thread::JoinHandle<()> {
        std::thread::spawn(f)
    }
}
"""), reject="concurrent LLBC")
    extract(tmp, SOURCE.replace("*guard += 1;", "*guard += 3;", 1))
    if os.environ.get("AENEAS_NATIVE"):
        certify(tmp)
        print("The unequal increments pass translation validation.")
    mutation_proof(tmp)
    print("Changing just the first Rust closure to += 3 breaks the Lean proof.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
