# A blocking Rust worker pool

For worker panics, retries and duplicate suppression see the [supervised pool](../recovery-pool).

[stream.rs](stream.rs) is the A6 and A7 example. The parent starts a
runtime-sized set of reusable workers, sends a finite input one ticket
at a time, closes the queue, joins every thread and returns the completion
log. Both sizes must be positive. The Rust assertions reject zero before
spawning. The input can be much larger than the queue.

```rust
let results = run_stream(2, 1, [11, 22].into());
```

One possible execution is below. Each row shows the state after the action.
The producer can block between sends. The queue never needs two slots.

| Action | Queued | In progress | Completion log |
|---|---|---|---|
| Send 11 | 11 | | |
| Worker A takes 11 | | 11 | |
| Send 22 | 22 | 11 | |
| Close and notify all | 22 | 11 | |
| Worker B takes 22 | | 11, 22 | |
| B finishes | | 11 | 22 |
| A finishes | | | 22, 11 |
| Join all workers | | | 22, 11 |

The [Lean examples](Examples.lean) check this ordering with tickets 1
and 2, and exhibit a stuck state when the close broadcast is removed.

## Run the checks

Use the checkout's OCaml environment, pinned Charon with its matching
Rust nightly, rustfmt, Python 3.9+ and the [Lean backend](../../backends/lean).
From the checkout root run

```sh
(cd src && dune build main.exe)
examples/stream-pool/check.sh
```

To inspect just the extraction, run

```sh
tmp=$(mktemp -d)
(cd examples/stream-pool && charon rustc --preset=aeneas --no-dedup-serialized-ast \
  --dest-file="$tmp/stream.llbc" -- --crate-type lib --edition 2021 stream.rs)
src/_build/default/main.exe -backend lean -concurrent-pool "$tmp/stream.llbc" -dest "$tmp"
cat "$tmp/StreamProgram.lean" "$tmp/StreamProcess.lean"
```

The runner builds Lean with warnings as errors and audits 12 results.
[runtime.rs](runtime.rs) covers a 420-case matrix, single-worker FIFO,
empty shutdown, invalid sizes, closing with queued work, capacity-one
backpressure and 10,000 tickets. The runner bounds runtime to catch hangs.
[check.py](check.py) passes seven variants through Charon and Aeneas,
including renumbered temporaries and two forms of the wait predicate.
It compares the generated files byte for byte, rebuilds the identical
modules in isolation and tests 24 protocol mutations. A separate changed
Rust computation must extract successfully and break the correspondence proof.

## From Rust to the queue model

1. [StreamPool.ml](../../src/StreamPool.ml) follows values, transfers,
   tuple fields, condition-variable captures, option branches, iterator
   payloads, guard drops and handles. It requires the documented helpers,
   one shared mutex and condition variable, guarded FIFO operations and
   a join loop. It emits a register-independent instruction list per role.
   Ordinary Aeneas translates the pure identity worker separately.
2. [Monitor.lean](../../backends/lean/Aeneas/Concurrent/Monitor.lean)
   contains the A9 foundation. The decoder checks the loop and critical
   section structure and extracts the wait predicates and three notification
   decisions. The transition system is parameterized by the policy, ticket
   type and worker relation. Its state includes the producer's unsent input,
   a shared [Channel pool](../../backends/lean/Aeneas/Concurrent/Channel.lean),
   join status, a blocked producer flag and a count of sleeping readers.
   Releasing a guard after a broadcast makes waiters eligible to recheck.
   Spurious wakeups are allowed.
3. [MonitorProof.lean](../../backends/lean/Aeneas/Concurrent/MonitorProof.lean)
   proves that erasing sleep state gives exactly the prefixes of a
   single-producer, bounded-worker restriction of Channel. Each such
   prefix is reachable in Channel. The reverse proof schedules only ready
   participants. Every taken prefix is a permutation of active and completed
   tickets, preserving multiplicities. Close permits draining and prevents
   later sends.
4. [Progress.lean](../../backends/lean/Aeneas/Concurrent/Progress.lean)
   proves that every unfinished reachable state has a productive transition.
   Each one reduces the remaining work by one. Initially the measure is
   three times the input length plus two, counting send, take, finish,
   close and the collective join. Waiting and waking leave it unchanged.
   Termination assumes that when productive work is available, some
   productive step eventually occurs. There is no bound on elapsed time.
5. [StreamEndToEnd.lean](../../backends/lean/Aeneas/Concurrent/StreamEndToEnd.lean)
   connects the generated program and worker to the generic results.
   See `prefixes` for bidirectional prefix correspondence, `verified` for
   the exact set of reports, `fifo_order` and `safety` for prefix invariants,
   and `deadlock_free` and `fair_completion` for progress.

## Scope

The machine-checked argument starts with the extracted monitor instructions
and the Aeneas translation of `process`. It trusts rustc, Charon, native
lowering and the modeled semantics of the Rust library. Shared operations
are linearized at the mutex, workers are interchangeable, and individual
successful joins are observed together because their only visible effect
is availability of the final log. Notification makes threads eligible to
run, without promising the OS will schedule them.

The example has a single producer with a finite input and a private send
helper. It assumes successful allocation, spawning, locking and joins.
Poison, worker failures, unbounded external sources, multiple independent
producers and general Rust concurrency require further semantics. For
zero sizes and one dequeue per worker see the [batch pool](../dynamic-pool).
