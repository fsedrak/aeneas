#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
bin=$PWD/src/_build/default/main.exe
dest=$PWD/backends/lean/Aeneas/Concurrent
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in examples/ownership/increments.rs examples/bounded-pool/core_queue.rs; do
  name=$(basename "$file" .rs)
  (cd "$(dirname "$file")" && charon rustc --preset=aeneas --dest-file="$tmp/$name.llbc" -- --crate-type lib --edition 2021 "$name.rs")
  "$bin" -backend lean "$tmp/$name.llbc" -dest "$tmp"
done
for file in "$tmp"/*.lean; do
  if [[ ${1:-} == --regenerate ]]; then cp "$file" "$dest"; fi
  diff -u "$dest/$(basename "$file")" "$file"
done
