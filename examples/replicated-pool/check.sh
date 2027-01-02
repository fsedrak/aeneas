#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ ${1:-} != --proof-only ]]; then
    rustfmt --edition 2021 --check replica.rs node.rs
    rustc --edition 2021 -D warnings --test replica.rs -o "$tmp/tests"
    mkdir "$tmp/crash"
    # Isolate the crash-child spawn from tests that immediately reacquire file locks.
    RUST_TEST_THREADS=1 TEST_ROOT="$tmp/crash" python3 -c 'import subprocess,sys; subprocess.run([sys.argv[1]],check=True,timeout=60)' "$tmp/tests"
    flags=(--edition 2021 -D warnings replica.rs)
    rustc "${flags[@]}" -o "$tmp/node"
    rustc "${flags[@]}" --cfg replica_test -o "$tmp/test-node"
    python3 -Bu cluster.py "$tmp/test-node"
    if [[ ${1:-} == --runtime-only ]]; then exit 0; fi
fi
cd ../../backends/lean
lake build Aeneas.Concurrent.TcpProof Aeneas.Concurrent.PeerInterleaving --wfail
lake env lean -DwarningAsError=true ../../examples/replicated-pool/Examples.lean | tee "$tmp/audit"
python3 - "$tmp/audit" <<'AUDIT'
from pathlib import Path
import re
import sys
audit = Path(sys.argv[1]).read_text()
deps = re.findall(r"depends on axioms: \[([^\]]*)\]", audit)
if len(deps) + audit.count("does not depend on any axioms") != 277 or any(
    {a.strip() for a in d.split(",")} - {"propext", "Classical.choice", "Quot.sound"} for d in deps
):
    raise SystemExit("missing audit or unexpected proof dependency")
AUDIT
lake env python3 -Bu ../../examples/replicated-pool/check.py
