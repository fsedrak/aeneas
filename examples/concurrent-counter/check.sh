#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
backend=../../backends/lean

rustfmt --edition 2021 --check main.rs
rustc --edition 2021 -D warnings --test main.rs -o "$tmp/native"
"$tmp/native"

# Use a stable file name so generated module names and source comments match.
charon rustc --preset=aeneas --dest-file="$tmp/counter.llbc" -- \
  --crate-type lib --edition 2021 counter.rs
aeneas -backend lean "$tmp/counter.llbc" -dest "$tmp"
diff -u "$backend/Aeneas/Concurrent/Counter.lean" "$tmp/Counter.lean"

cd "$backend"
lake build Aeneas.Concurrent.CounterTests --wfail
cat > "$tmp/Audit.lean" <<'LEAN'
import Aeneas.Concurrent.CounterTests
open Aeneas.Concurrent.Counter
#print axioms two_thread_counter
#print axioms missing_lock_rejected
#print axioms split_critical_section_loses_update
#print axioms Aeneas.Concurrent.Mutex.acquire
#print axioms Aeneas.Concurrent.Mutex.release
LEAN
lake env lean "$tmp/Audit.lean" | tee "$tmp/axioms"
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat|trustCompiler' "$tmp/axioms"; then
  echo 'Proof used a placeholder or a trusted native computation' >&2
  exit 1
fi
