"""Compile each case through rustc and Charon before testing native lowering."""
import os
from pathlib import Path
import subprocess

from llbc_fixture import renumber

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "backends/lean"
MOD = Path("Aeneas/Concurrent")
BIN = ROOT / "src/_build/default/main.exe"


def run(folder, *cmd, error=None, env=None):
    result = subprocess.run(cmd, cwd=folder, env=env, timeout=120, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if error is None and result.returncode == 0:
        return
    if error and result.returncode and error in result.stdout:
        return
    raise RuntimeError(f"{folder.name}: {cmd} expected {error!r}\n{result.stdout}")


def extract(base, name, src, reject=False, *, suite):
    rust = suite.lower() + ".rs"
    path = base / name
    dest = path / MOD
    dest.mkdir(parents=True)
    (path / rust).write_text(src)
    run(path, "charon", "rustc", "--preset=aeneas", "--no-dedup-serialized-ast",
        "--dest-file=input.llbc", "--", "--crate-type", "lib", "--edition", "2021", rust)
    if name == "renumber":
        renumber(path / "input.llbc")
    run(path, BIN, "-backend", "lean", "-concurrent-pool", "input.llbc", "-dest", dest,
        error="LLBC" if reject else None)
    if reject:
        if list(dest.glob("*.lean")):
            raise RuntimeError("Rejected crate produced output")
        print("Rejected", name)
        return
    run(path, "diff", "-u", LEAN / MOD / f"{suite}Program.lean", dest / f"{suite}Program.lean")
    if not name.startswith("bad_process"):
        run(path, "diff", "-u", LEAN / MOD / f"{suite}Process.lean", dest / f"{suite}Process.lean")
    print("Extracted", name)
    return path


def verify(path, negative=False, *, suite):
    # Hide every module being regenerated, including stale local oleans.
    lib = LEAN / ".lake/build/lib/lean"
    modules = [suite + "Process", suite + "Program"]
    if suite == "Recovery":
        modules.append("RecoveryProof")
    modules.append(suite + "EndToEnd")
    for pattern in ("Aeneas.*", "Aeneas/*", "Aeneas/Concurrent/*"):
        for item in lib.glob(pattern):
            out = path / item.relative_to(lib)
            if item.name.split(".")[0] not in modules and not out.exists():
                out.symlink_to(item)
    env = dict(os.environ, LEAN_PATH=str(path) + os.pathsep + os.environ["LEAN_PATH"])
    for name in modules:
        file = MOD / (name + ".lean")
        if name.endswith(("Proof", "EndToEnd")):
            (path / file).write_bytes((LEAN / file).read_bytes())
        fail = negative and name == modules[2]
        run(path, "lean", "-DwarningAsError=true", "-o", file.with_suffix(".olean"), file,
            env=env, error="unsolved goals" if fail else None)
        if fail:
            print("Changed worker broke correspondence", path.name)
            return
    print("Verified regenerated Lean modules")
