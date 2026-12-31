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
python3 -B src/concurrent/places.py "$out/direct.llbc" counter > "$out/Aeneas/Concurrent/Places.lean"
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

## A2. Checking a translation

After the build above, check the standalone source in a fresh directory.

```sh
(cd backends/lean && lake env python3 -B ../../examples/direct-counter/certify.py ../../examples/direct-counter/direct.rs)
```

The driver requires a top-level function named counter. It writes new modules
in an isolated directory, then compiles [Validate.lean](Validate.lean) against
those modules. It never takes the example correctness theorem as a premise.
For example, changing the first increment to three still yields a valid
translation. The theorem that the result is two then fails.

* The native compiler emits [Witness](../../backends/lean/Aeneas/Concurrent/Witness.lean)
  containing the initializer, both addends, join order and an equality with
  the generated target functions. Lean checks that equality by reduction.
* [places.py](../../src/concurrent/places.py) independently imports structured
  Charon statements including local numbers, field and dereference projections,
  closure type IDs, captures, handle moves, guard accesses and conditional
  cleanup sequences. Its input precedes optimization. It shares Charon naming
  helpers with the prototype. It does not call the prototype lowering pass.
* [Layout](../../backends/lean/Aeneas/Concurrent/Layout.lean) checks the
  complete three-block register layout including the exceptional edges.
  The two closures must have distinct keys. Unknown effects, missing stores,
  wrong guard drops, altered cleanup, swapped captures, missing joins and
  incompatible initial values fail validation. A different compiler layout
  can require a new proof even when the program is equivalent.
* [CheckedDirect](../../backends/lean/Aeneas/Concurrent/CheckedDirect.lean)
  derives the protected value from the validated blocks and proves a complete
  source execution exists. Normal prefixes simulate Joined.Reach. A separate
  per-thread event plan retains normal observations, resume and double-fault
  termination. Local moves do not emit events. The exceptional trace theorem
  preserves cleanup plans and overapproximates which calls can fail. It does
  not compute Rust destructor effects or prove recovery after an unwind.

The checked fragment has two straight-line closures on one shared allocation
with literal u64 additions and a final protected read. The native pass
accepts additional programs, including larger static groups and inline
guards. Passing extraction alone gives no layout certificate. The trusted
boundary includes rustc, Charon, the JSON reader and its type and name
resolution, the semantics of the supported operations, and the standard
library contracts. The proofs start from the imported blocks. They do not
establish a semantics for arbitrary Rust or arbitrary LLBC control flow.

## A3. Multiple workers and independent locks

[Ownership](../../backends/lean/Aeneas/Concurrent/Ownership.lean) imports
the Aeneas translation of [increments.rs](../ownership/increments.rs).
The loop invariant keeps the current value plus remaining iterations
constant. The remaining iterations strictly decrease. The Rust helper
checks capacity before writing and the rank test requires strict increase.
A rank prevents cycles only if every wait follows that discipline.

Group.Run models finite interleaved spawn, acquisition, publication and
successful join. Each worker captures one allocation and executes its loop
under one guard. Machine.Step additionally covers poison, unwind before
the store and failed joins. The thread map keeps consumed handles terminal.
The allocation map gives exclusive ownership and a frame rule for other
cells. These finite maps suffice here because each worker holds at most one
guard during updates and no heap-shaped payloads cross the boundary.

For each allocation the protected value plus outstanding increments equals
its target. Group.all_joined discharges the pending list from the empty
handle list. Group.feasible constructs a successful schedule for any group
within bounds, including the empty group. An allocation with n workers each
performing k increments therefore finishes at x + n × k. The six workers
in [main.rs](../ownership/main.rs) give 17 and 32. The Rust thread creation
and lock adapter implement the modeled protocol by convention. Only the
helper, arithmetic loop and admission checks are extracted here. The native
counter pass does not translate arbitrary thread creation loops.

## A4. Bounded worker pool

[PoolProof](../../backends/lean/Aeneas/Concurrent/PoolProof.lean) proves
refinement of [core_queue.rs](../bounded-pool/core_queue.rs) operations to
[Channel](../../backends/lean/Aeneas/Concurrent/Channel.lean) for all
interleavings in QueueProof.Run. The implementation has two queued slots.
The abstract conservation theorem also works for other capacities.
A send and a take linearize when the corresponding state is installed
under the queue mutex. Jobs move by value to a receiver. The proof allows
any receiver to finish next. Unique accepted jobs imply unique replies.
The proof distinguishes cancellation after dequeue, disconnect abandoning
queued jobs, and loss of a reply after completion. Closing permits draining.

[pool.rs](../bounded-pool/pool.rs) runs two real consumers and synchronizes
them after both dequeues. The adapter must hold the mutex during transitions,
pass the owned ticket exactly once to finish, and send only the returned
reply. The proofs cover the extracted transition functions under these
contracts. They do not verify OS scheduling, the mutex implementation,
the barrier or the entire Rust harness. Eventual delivery would require
fair scheduling, available workers, successful execution, recovery and
retried delivery. No switch to a new Verifold runtime is implied.

The bounded-pool check regenerates both Rust cores, compares the generated
Lean files, runs both examples 100 times, tests poison after unwind and
compiles two negative Rust mutations. One changes the increment and one
returns the second queued ticket first. Both must break Lean proofs.
Use `examples/direct-counter/cores.sh --regenerate` only when updating
the checked-in generated core modules intentionally.
