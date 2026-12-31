#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../backends/lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
rustc --edition 2021 -D warnings ../../examples/bounded-pool/pool.rs -o "$tmp/pool"
lake build Aeneas.Concurrent.Channel --wfail
"$tmp/pool" >"$tmp/Trace.lean"
lake env lean -DwarningAsError=true "$tmp/Trace.lean"
