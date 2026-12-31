# Extracting two ordinary Rust threads into Lean

[direct.rs](direct.rs) is the entire program under test. It creates one
`Arc<Mutex<u64>>`, captures a clone in each of two move closures, increments
the guarded value and joins both handles before reading the result. It uses
the Rust standard library directly. No Rust instruction streams, interpreter,
macros or verification annotations are required.

## Native extraction

Use the OCaml environment for this checkout and the Charon revision in
`charon-pin`. Build the executable and run the native regression suite from
the repository root. The commands below also check the bounded pool example.

```sh
(cd src && dune build main.exe)
AENEAS_NATIVE=1 examples/direct-counter/check.sh
examples/bounded-pool/check.sh
```

To inspect the generated modules in isolation, run the following commands.

```sh
out=$(mktemp -d)
mkdir -p "$out/Aeneas/Concurrent"
charon rustc --preset=aeneas --no-dedup-serialized-ast --dest-file="$out/direct.llbc" -- --crate-type lib --edition 2021 examples/direct-counter/direct.rs
src/_build/default/main.exe -backend lean -concurrent counter "$out/direct.llbc" -dest "$out/Aeneas/Concurrent"
python3 -B src/concurrent/source.py "$out/direct.llbc" counter > "$out/Aeneas/Concurrent/Source.lean"
```

[Concurrent.ml](../../src/Concurrent.ml) runs before sequential simplification.
It accepts a nonempty static group of spawns with one addition each on the
same mutex. Groups of two use Joined. Other sizes use Many, whose completed
executions are permutations of joined critical sections. Three.lean is tested
against freshly generated code with three workers and reversed first join.
The original driver remains available for comparison.

## Prototype reproduction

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
both modules in a temporary directory, compares all lines after the generator banner and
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

## What the prototype extracts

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


## Proof coverage

[CheckedDirect](../../backends/lean/Aeneas/Concurrent/CheckedDirect.lean)
links the two-worker output to a separately imported, normalized list of
source effects. Lean checks the certificate, proves forward simulation of
normal prefixes, preserves the addition result and constructs a completed
source run. Importing raw LLBC, resolving captures, classifying effects and
library semantics are trusted. In particular the Python reader resolves the
one supported allocation before emitting lock 0. A second allocation is
rejected. Unwinding, poisoning and exceptional control flow are excluded.

[Many](../../backends/lean/Aeneas/Concurrent/Many.lean) proves counting by
induction under the u64 bound. The repeated-increment theorem assumes a
schedule containing k releases per worker. Independent counts assume two
valid schedule projections. Lock order is a hypothesis of the no-cycle
theorem. These extensions and the noncommuting pair are model results.
The native compiler still rejects loops, helper calls and nested locks.

[Channel](../../backends/lean/Aeneas/Concurrent/Channel.lean) proves ticket
conservation and capacity for all modeled executions. Queue insertion and
front removal linearize under the queue mutex. The Rust example emits a
Lean proof trace for one run including backpressure, rejection after close,
cancellation and completion. Disconnect is a separate model fixture.
This trace relies on honest instrumentation. It does not establish source
refinement of the pool. Progress would require scheduling, live consumers,
successful processing and a way to retry lost work or undelivered replies.
