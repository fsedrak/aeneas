# Extracting two ordinary Rust threads into Lean

[direct.rs](direct.rs) is the entire program under test. It creates one
`Arc<Mutex<u64>>`, captures a clone in each of two move closures, increments
the guarded value and joins both handles before reading the result. It uses
the Rust standard library directly. No Rust instruction streams, interpreter,
macros or verification annotations are required.

## Reproduce

Use Python 3.9+, rustc, rustfmt, and the matching Charon and Aeneas executables
on PATH. The tested [Aeneas release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.30-f06cd91)
bundles both binaries. Charon uses Rust nightly-2026-11-25. The Lean backend
pins Lean 4.38.0-rc2. Run from the repository root with the backend's normal
dependencies installed.

```sh
(cd backends/lean && lake exe cache get)
./examples/direct-counter/check.sh
```

The check builds the proof, runs the real Rust program 100 times, regenerates
both modules in a temporary directory, verifies byte-for-byte agreement and
audits theorem dependencies. It tests rejected programs and confirms that
changing only the first closure to `+= 3` breaks the proof in an isolated
Lean build.

To regenerate after changing the Rust source, run the opt-in compiler driver.

```sh
python3 src/concurrent/extract.py examples/direct-counter/direct.rs \
  --entry counter --dest backends/lean/Aeneas/Concurrent
(cd backends/lean && lake build Aeneas.Concurrent.DirectProof --wfail)
```

The driver writes `Sections.lean` and `Direct.lean`. Use a separate destination
for experiments. The usual sequential Aeneas command alone does not retain
the shared write through the dropped guard.

## What gets extracted

1. Charon emits structured LLBC with the Aeneas preset and unshared JSON nodes.
2. [The concurrent pass](../../src/concurrent/extract.py) follows the allocation,
   Arc clones, closure captures, handle moves, successful joins and final read.
   It resolves each closure by type identity and checks the chain from lock and
   unwrap through mutable dereference, checked addition, store and guard drop.
   It requires both joins before the final lock and a return of the observed value.
3. The pass projects the initialization and both critical sections to pure LLBC.
   It substitutes the protected snapshot for the dereference operand and keeps
   each original arithmetic operation, literal and source span. Aeneas performs
   symbolic execution and emits [Sections.lean](../../backends/lean/Aeneas/Concurrent/Sections.lean).
   The driver emits [Direct.lean](../../backends/lean/Aeneas/Concurrent/Direct.lean)
   binding those three functions to the extracted join order.
4. [Joined.lean](../../backends/lean/Aeneas/Concurrent/Joined.lean) defines a
   reachability relation. A worker can acquire before the second spawn. Only
   the guard owner can publish. Each release removes one pending worker and a
   join requires that worker to have published. The critical section has no
   other observable effect, so its update is represented at guard release.

## Guarantee and assumptions

[DirectProof.lean](../../backends/lean/Aeneas/Concurrent/DirectProof.lean)
proves `direct.two_thread_counter` for all completed executions in that relation.
The key invariant is `value + number of pending workers = 2`. Pending workers
are a subset of unjoined workers, so both joins imply the parent reads two.
`guard_safe` proves the checked arithmetic succeeds. `either_order` constructs
both acquisition orders. `progress` rules out a stuck unfinished state.
The proof has no schedule depth bound. A scheduler can still starve a thread.

The trusted boundary includes Rust and Charon, the new LLBC pass, Aeneas
translation and the standard library contracts for sharing, exclusive locking,
visibility on guard drop, spawn and join. The correspondence between LLBC
and the Lean relation is not itself proved. The model assumes successful
allocation and thread creation, unpoisoned locks and normal returns.

The accepted fragment is a zero-argument u64 function with a literal initializer,
two straight-line spawns sharing one allocation, one guarded checked addition
by a u64 literal per closure, two unwrapped joins and a final protected read.
Either join order is supported. The pass depends on the pinned Charon schema.
Loops, arbitrary closures, helpers, extra allocations, multiple critical sections,
early reads, unwind paths and weak-memory atomics are outside this fragment.
