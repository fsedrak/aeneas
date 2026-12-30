# A two-thread counter with Aeneas and Lean

Two threads share an `Arc<Mutex<u64>>`. Each takes the mutex, reads the counter,
adds one and releases the guard. The parent joins both threads. The theorem
[`two_thread_counter`](../../backends/lean/Aeneas/Concurrent/CounterProof.lean)
proves the final value is **2** for every completed schedule of the extracted
program under the semantics below. It also proves that a completed schedule exists.

## Reproduce

From the repository root, with Lean from `backends/lean/lean-toolchain` and the
usual Aeneas dependencies installed, run the proof and negative examples alone.

```sh
cd backends/lean
lake exe cache get
lake build Aeneas.Concurrent.CounterTests --wfail
```

For the full check, put matching `charon` and `aeneas` binaries on PATH.
This example was generated with the [f06cd91 release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.30-f06cd91),
Charon from the same release, Rust nightly-2026-11-25 and Lean 4.38.0-rc2.
Run from the repository root with rustc and rustfmt installed.

```sh
./examples/concurrent-counter/check.sh
```

This executes 100 native runs, translates the Rust core through Charon and
Aeneas in a temporary directory, compares the output byte for byte against
[Counter.lean](../../backends/lean/Aeneas/Concurrent/Counter.lean), builds the
proofs with warnings treated as errors and prints their axiom dependencies.
If a Rust change is intentional, regenerate the file from this example directory.

```sh
tmp=$(mktemp -d)
charon rustc --preset=aeneas --dest-file="$tmp/counter.llbc" -- --crate-type lib --edition 2021 counter.rs
aeneas -backend lean "$tmp/counter.llbc" -dest ../../backends/lean/Aeneas/Concurrent
```

## What the proof covers

[The Rust core](counter.rs) defines parent and worker instruction streams, the
initial value, and checked increment. The native runner and Lean scheduler
interpret these same streams. Parent instructions spawn or join a named child.
Each worker has a private snapshot. A scheduler can switch threads after any
instruction, including between the read and write. A blocked acquire or join
waits. Access without ownership is a fault.

- [Mutex.lean](../../backends/lean/Aeneas/Concurrent/Mutex.lean) models one
  exclusive permission shared between a mutex and two worker contexts. Acquiring
  and releasing move that permission and preserve the other worker's share.
- [Schedule.lean](../../backends/lean/Aeneas/Concurrent/Schedule.lean) proves
  that a successful exhaustive check implies safety for every reachable state.
  The counter has four parent instructions and four per child. The checker
  rejects a remaining enabled transition at depth 12. Arbitrarily many scheduler
  delays leave the state unchanged. No fairness assumption is needed for safety.
- [CounterProof.lean](../../backends/lean/Aeneas/Concurrent/CounterProof.lean)
  connects the extracted arrays to that check. At every reachable state the
  counter equals the sum of both write counts. Each worker writes at most once.
  Every pending snapshot agrees with the shared value, is less than two, and
  admits a successful extracted u64 increment. At completion each worker has
  written once and the mutex is available. No reachable unfinished state is
  deadlocked. A scheduler can still delay a thread forever.
- [CounterTests.lean](../../backends/lean/Aeneas/Concurrent/CounterTests.lean)
  exhibits a lost update if workers release and reacquire between the read and
  write. Both read zero, both write one and both join. Omitting acquisition
  entirely is separately rejected by the checker.

## Boundary

This is a restricted instruction-set extension to the Lean backend. Aeneas
extracts the Rust core. The [native interpreter](main.rs) is trusted to implement
the operational semantics. In particular we assume successful spawning, proper
Arc sharing, mutex exclusion and visibility, guard drop and join behavior.
The translation, Rust compiler and runtime are trusted. The proof excludes OS
failures, poisoning, panics in the adapter, and arbitrary atomics or weak-memory
programs. Direct extraction of general Rust thread closures and a general
concurrent separation logic remain open work.
