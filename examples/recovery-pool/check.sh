#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
rustfmt --edition 2021 --check recovery.rs runtime.rs
rustc --edition 2021 -D warnings --test runtime.rs -o "$tmp/tests"
python3 -c 'import subprocess,sys; subprocess.run([sys.argv[1]],check=True,timeout=90)' "$tmp/tests"
cd ../../backends/lean
lake build Aeneas.Concurrent.RecoveryEndToEnd --wfail
lake env lean -DwarningAsError=true ../../examples/recovery-pool/Examples.lean | tee "$tmp/audit"
python3 - "$tmp/audit" <<'AUDIT'
from pathlib import Path
import re
import sys
audit = Path(sys.argv[1]).read_text()
deps = re.findall(r"depends on axioms: \[([^\]]*)\]", audit)
if len(deps) + audit.count("does not depend on any axioms") != 16 or any(
    set(d.split(", ")) - {"propext", "Classical.choice", "Quot.sound"} for d in deps
):
    raise SystemExit("missing audit or unexpected proof dependency")
AUDIT
lake env python3 -Bu ../../examples/recovery-pool/check.py
