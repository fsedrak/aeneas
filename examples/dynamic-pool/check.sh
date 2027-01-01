#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
rustfmt --edition 2021 --check runtime.rs
rustc --edition 2021 -D warnings --test runtime.rs -o "$tmp/tests"
python3 -c 'import subprocess,sys; subprocess.run([sys.argv[1]],check=True,timeout=90)' "$tmp/tests"

cd ../../backends/lean
lake build Aeneas.Concurrent.BatchEndToEnd --wfail
lake env lean -DwarningAsError=true ../../examples/dynamic-pool/Examples.lean | tee "$tmp/audit"
python3 - "$tmp/audit" <<'AUDIT'
import sys,re
from pathlib import Path
deps = re.findall(r"depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text())
if len(deps) != 7 or any(set(d.split(", ")) - {"propext", "Classical.choice", "Quot.sound"} for d in deps):
    raise SystemExit("unexpected proof dependencies or missing audit")
AUDIT
lake env python3 -Bu ../../examples/dynamic-pool/check.py
