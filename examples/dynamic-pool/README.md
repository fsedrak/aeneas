# A runtime-sized Rust batch pool

For a producer that sends while workers repeatedly receive, see the [blocking pool](../stream-pool).

[batch.rs](batch.rs) accepts a worker count, queue capacity, FIFO of u32
tickets, cancellation value and notification-loss flag. A single extraction
covers all runtime sizes, including zero. The parent admits the first
`min(capacity, jobs.len())` tickets and returns the overflow separately.
Each worker tries one pop under the shared mutex, releases the guard, waits
at the barrier and routes its ticket. The parent joins in spawn order.

For example, take 3 workers, capacity 2, tickets [7, 8, 9], cancellation
value 7 and reliable delivery. Suppose workers acquire the lock in order
2, 0, 1. The report has rejected tickets [9], the following replies in
handle order, and no remaining tickets.

| Handle | Pop | Delivery | Cancellation |
| --- | --- | --- | --- |
| 0 | 8 | 8 | none |
| 1 | empty | none | none |
| 2 | 7 | none | 7 |

With just one worker, 8 remains queued. With notification loss, completed
jobs lose their delivery and cancellations remain visible. Repeated ticket
values count separately. See [Examples.lean](Examples.lean) for executable
examples and a theorem instance with 10,000 workers.

## Run

Use this checkout's OCaml environment, the pinned Charon and its matching
nightly, rustfmt, Python 3.9+ and the [Lean backend](../../backends/lean).
From the checkout root run

```sh
(cd src && dune build main.exe)
examples/dynamic-pool/check.sh
```

For extraction alone use

```sh
tmp=$(mktemp -d)
(cd examples/dynamic-pool && charon rustc --preset=aeneas --no-dedup-serialized-ast \
  --dest-file="$tmp/batch.llbc" -- --crate-type lib --edition 2021 batch.rs)
src/_build/default/main.exe -backend lean -concurrent-pool "$tmp/batch.llbc" -dest "$tmp"
python3 -B src/concurrent/batch_source.py "$tmp/batch.llbc" > "$tmp/BatchSource.lean"
```

## What is checked

* [BatchPool.ml](../../src/BatchPool.ml) follows argument origins, moves,
  references, projections, closure types, iterator edges, resource drops
  and join handles in structured LLBC. The worker range and barrier must
  use the same count. The range and admission limit can also be literals.
  The pass emits BatchProgram and uses ordinary Aeneas translation for
  the Rust route function in BatchRoute.
* [batch_source.py](../../src/concurrent/batch_source.py) reads Charon
  independently and emits BatchSource with the bounds and effects grouped
  by parent, worker and join mapper. The Lean link checks these effects,
  barrier width and the generated program against the supported protocol.
* [BatchProof.lean](../../backends/lean/Aeneas/Concurrent/BatchProof.lean)
  proves the extracted routing policy and relates indexed lookup by
  acquisition rank to recursive FIFO pops. [Batch.lean](../../backends/lean/Aeneas/Concurrent/Batch.lean)
  constructs a path in the existing Channel pool model by admitting and
  closing the queue, popping, then finishing or cancelling in any completion
  order. Both orders are arbitrary permutations of all worker IDs.
* [BatchEndToEnd.lean](../../backends/lean/Aeneas/Concurrent/BatchEndToEnd.lean)
  specializes the proof to the checked-in Rust extraction. `verified`
  gives equality of possible reports with the imported protocol and
  reachability of a matching model state. `per_schedule` preserves each
  handle slot, overflow and pending suffix. Completions and cancellations
  are compared up to permutation. `successful` supplies a witness for
  every input in the model.

The proof starts at the normalized LLBC contract. It trusts rustc, Charon,
the two readers and the modeled library behavior. It assumes successful
allocation, spawning, locking and joins. It does not establish scheduler
fairness, OS resource availability, panic recovery or general Rust memory
semantics. The supported protocol is one preloaded batch with one pop per
worker. It requires the documented entry signature, route helper and
synchronization pattern. Other loop shapes, live producers and alternative
join strategies need their own semantics. The [original no-argument
pool](../bounded-pool) retains its separate extraction path and examples
of disconnect and failure.

## Regression coverage

[runtime.rs](runtime.rs) compares actual threaded runs with an independent
FIFO calculation across 448 combinations, plus focused checks including
64 workers and 10,000 jobs. [check.py](check.py) regenerates the checked-in
files, reverses LLBC temporary numbering, varies names, aliases, setup and
capture order, explicitly drops the guard and tests literal sizes. It
rebuilds the proof against each fresh output, checks rejection of invalid
protocols and requires a changed cancellation predicate to break the proof.
The shell runner also audits seven Lean results for unexpected axioms.
