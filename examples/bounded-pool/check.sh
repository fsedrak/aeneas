#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
examples/direct-counter/cores.sh
rustfmt --edition 2021 --check examples/bounded-pool/pool.rs
rustc --edition 2021 -D warnings --test examples/bounded-pool/pool.rs -o "$tmp/worker-tests"
"$tmp/worker-tests"
rustc --edition 2021 -D warnings examples/bounded-pool/pool.rs -o "$tmp/pool"
rustc --edition 2021 -D warnings examples/ownership/main.rs -o "$tmp/locks"
rustc --edition 2021 --test examples/ownership/main.rs -o "$tmp/failures"
"$tmp/failures"
for i in {1..100}; do "$tmp/pool"; "$tmp/locks"; done
cd backends/lean
lake build Aeneas.Concurrent.PoolEndToEnd Aeneas.Concurrent.Ownership --wfail
lake env lean -DwarningAsError=true ../../examples/bounded-pool/Examples.lean | tee "$tmp/audit"
python3 - "$tmp/audit" <<'AUDIT'
import sys,re
from pathlib import Path
deps = re.findall(r"depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text())
if len(deps) != 6 or any(set(d.split(", ")) - {"propext", "Classical.choice", "Quot.sound"} for d in deps):
    raise SystemExit("unexpected proof dependencies or missing audit")
AUDIT
lake env python3 -Bu ../../examples/bounded-pool/check_pool.py
../../examples/bounded-pool/mutations.sh
