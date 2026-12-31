#!/usr/bin/env bash
# Run after the normal proof build. All generated files stay outside Lake's cache.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
backend="$root/backends/lean"
export LEAN_PATH="$tmp:$(cd "$backend" && lake env printenv LEAN_PATH)"
export ELAN_TOOLCHAIN=$(cat "$backend/lean-toolchain")
cd "$tmp"
check_mutation() {
  local src=$1 name=$2 proof=$3 edit=$4 stem
  stem=$(basename "$src" .rs)
  sed "$edit" "$root/examples/$src" > "$stem.rs"
  if cmp -s "$stem.rs" "$root/examples/$src"; then exit 1; fi
  charon rustc --preset=aeneas --dest-file="$stem.llbc" -- --crate-type lib --edition 2021 "$stem.rs"
  "$root/src/_build/default/main.exe" -backend lean "$stem.llbc" -dest .
  lean -o "$name.olean" "$name.lean"
  sed "s/public import Aeneas.Concurrent.$name/public import $name/" \
    "$backend/Aeneas/Concurrent/$proof.lean" > "$proof.lean"
  if lean "$proof.lean" > "$proof.log" 2>&1; then
    echo "Unexpected success for $src" >&2
    exit 1
  fi
  if ! grep -Eq 'unsolved goals|grind.*failed|tactic.*failed' "$proof.log"; then
    cat "$proof.log" >&2
    exit 1
  fi
  echo "Rejected Rust mutation in $src"
}
check_mutation ownership/increments.rs Increments Ownership 's/x + 1/x + 2/'
check_mutation bounded-pool/core_queue.rs CoreQueue PoolProof 's/Queue::One(z), Some(y)/Queue::One(y), Some(z)/'
