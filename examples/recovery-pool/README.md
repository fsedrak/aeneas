# Supervised worker recovery

For coordinator restarts and cross-process leases see the [durable UDP pool](../durable-pool).

[recovery.rs](recovery.rs) extends the [blocking pool](../stream-pool)
with duplicate suppression and bounded recovery from a child thread panic.
The producer admits the first submission for each ID, in input order.
The first submission determines the payload and retry policy even if it
ultimately fails. The set lives for one call.

```rust
let results = run_recovery(2, 1, [
    (7, 42, 2, 2),
    (8, 42, 3, 2),
    (7, 99, 0, 0),
].into());
```

Each job contains four `u32` fields. They hold its ID, payload, number of
initial attempts that should panic, and retry budget. The example uses a
deterministic fault injector so the same real panic paths can be replayed.
Each report contains the original job, an optional result and retries used.

| ID | Child attempts | Report |
|---|---|---|
| 7 | panic, panic, success | `((7,42,2,2), Some(42), 2)` |
| 8 | panic, panic, panic | `((8,42,3,2), None, 2)` |

The conflicting payload 99 never runs. Both distinct IDs with payload 42
survive admission. Either report can come first.

## How ownership survives a panic

1. A supervisor removes one job under the queue mutex. It retains the
   original job locally and releases the guard before spawning the child.
2. The child computes a value and asserts that the attempt succeeded.
   A failed assertion unwinds the child. The supervisor observes the error
   through `join`. No child holds the queue lock or publishes a result.
3. On failure with budget left, the supervisor launches another child
   for the same job. Recovery needs no free queue slot and remains possible
   after the producer has closed the queue.
4. The supervisor appends one success or exhaustion report under the
   mutex, then takes another job. The parent joins every supervisor before
   reading the log.

The initial attempt is numbered zero. A budget of zero still permits one
attempt. An inclusive range avoids computing `budget + 1` in a Rust u32.
The model uses natural numbers for attempt indices and proves they stay
within the job's u32 budget.

## Verification boundary

[StreamPool.ml](../../src/StreamPool.ml) follows typed LLBC values through
the shared monitor, the hash-set insertion branch, the attempt range,
child captures, panic assertion, join discriminant and both report paths.
It generates [RecoveryProgram](../../backends/lean/Aeneas/Concurrent/RecoveryProgram.lean).
Ordinary Aeneas translates the pure [worker decision](../../backends/lean/Aeneas/Concurrent/RecoveryProcess.lean).

The machine-checked proof starts at those two artifacts. It trusts rustc,
Charon, native lowering and the stated library semantics. The A9 extension
composes two new pieces with the previous monitor.

* [RecoveryIR](../../backends/lean/Aeneas/Concurrent/RecoveryIR.lean)
  checks the placement of the admission and recovery hooks. It proves
  insertion-based admission equals first-occurrence selection, and the
  retry loop agrees with an inductive sequence of child outcomes.
* [RecoverySteps](../../backends/lean/Aeneas/Concurrent/RecoverySteps.lean)
  is generic over ticket and result types, budgets and child behavior.
  A failed attempt changes just one supervisor counter. Erasing retries
  gives a monitor run, and every monitor run can be expanded into a
  bounded recovery trace. Other workers may interleave between crashes.
* [RecoveryProof](../../backends/lean/Aeneas/Concurrent/RecoveryProof.lean)
  proves the extracted worker produces the original payload when the
  attempt index reaches the injected failure count. Retries used equal
  the minimum of that count and the budget. Exhaustion projects to
  `Pool.Step.cancel` in [Channel](../../backends/lean/Aeneas/Concurrent/Channel.lean).
* [RecoveryEndToEnd](../../backends/lean/Aeneas/Concurrent/RecoveryEndToEnd.lean)
  proves both directions of observable prefix and report correspondence.
  `prefix_unique` excludes a second active or published copy of an ID.
  `verified` and `all_ids` establish exactly one terminal report per
  distinct input ID. `partition` relates the report tags to completed
  and abandoned jobs. `recover_active` covers arbitrary intermediate
  crash counts. `fair_completion` assumes a fair projected monitor schedule.

This is an in-memory, finite-input example with one producer. Queue
capacity bounds the shared FIFO. The admission set and final log can grow
with the number of distinct IDs. Each supervisor runs at most one child at
a time, with one new OS thread per attempt. Allocation, spawning, supervisor
survival, successful synchronization, terminating child attempts and
unwinding panics are assumed. An abort, process loss, supervisor crash or
restart requires additional recovery mechanisms. An external side effect
performed inside a child could occur repeatedly. The once-per-ID guarantee
applies to publishing the report, within a single invocation.

## Reproduce

Use this checkout's OCaml environment, pinned Charon with its matching
nightly, rustfmt, Python 3.9+ and the [Lean backend](../../backends/lean).
From the repository root run

```sh
(cd src && dune build main.exe)
examples/recovery-pool/check.sh
```

For the generated files alone run

```sh
tmp=$(mktemp -d)
(cd examples/recovery-pool && charon rustc --preset=aeneas --no-dedup-serialized-ast \
  --dest-file="$tmp/recovery.llbc" -- --crate-type lib --edition 2021 recovery.rs)
src/_build/default/main.exe -backend lean -concurrent-pool "$tmp/recovery.llbc" -dest "$tmp"
cat "$tmp/RecoveryProgram.lean" "$tmp/RecoveryProcess.lean"
```

[runtime.rs](runtime.rs) runs 11 tests, including a 256-case matrix,
capacity-one recovery, conflicting duplicates, 10,000 submissions and
u32 bounds. [Examples.lean](Examples.lean) checks a concrete interleaving
with two supervisors, rejects duplicate reports and audits 16 proofs.
[check.py](check.py) compiles eight accepted layouts and compares both
generated artifacts byte for byte. It rejects 29 altered protocols, rebuilds
the proof against fresh artifacts and checks that changing either the Rust
failure threshold or returned payload breaks the proof.
