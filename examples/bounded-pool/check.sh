#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
examples/direct-counter/cores.sh
rustc --edition 2021 -D warnings examples/bounded-pool/pool.rs -o "$tmp/pool"
rustc --edition 2021 -D warnings examples/ownership/main.rs -o "$tmp/locks"
rustc --edition 2021 --test examples/ownership/main.rs -o "$tmp/failures"
"$tmp/failures"
for i in {1..100}; do "$tmp/pool"; "$tmp/locks"; done
cd backends/lean
lake build Aeneas.Concurrent.PoolProof Aeneas.Concurrent.Ownership --wfail
../../examples/bounded-pool/mutations.sh
