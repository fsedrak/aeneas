# Verifying the bounded Rust pool

For runtime worker counts and queue capacities, see the [dynamic pool](../dynamic-pool).

[run_pool](pool.rs) is the extraction entry. It returns a report so the
Rust assertions in main and the independent Lean specification can check
the same observations. No Rust interpreter or verification annotations are
required. This is an opt-in pass for one fixed two-receiver topology.

## Run the checks

Use the OCaml environment for this checkout and Charon from `charon-pin`
with its matching Rust nightly. Set up the [Lean backend](../../backends/lean)
and put charon, rustc, rustfmt, Python 3.9+ and lake on PATH.
Run from the repository root.

```sh
(cd src && dune build main.exe)
examples/bounded-pool/check.sh
```

For the Rust tests alone, run the following commands.

```sh
tmp=$(mktemp -d)
rustc --edition=2021 --test examples/bounded-pool/pool.rs -o "$tmp/tests"
"$tmp/tests"
```

To inspect the extraction in a fresh directory, run the following commands.

```sh
tmp=$(mktemp -d)
(cd examples/bounded-pool && charon rustc --preset=aeneas \
  --no-dedup-serialized-ast --dest-file="$tmp/pool.llbc" -- --edition 2021 pool.rs)
src/_build/default/main.exe -backend lean -concurrent-pool "$tmp/pool.llbc" -dest "$tmp"
python3 -B src/concurrent/pool_source.py "$tmp/pool.llbc" > "$tmp/PoolSource.lean"
for name in CoreQueue PoolProgram PoolSource; do
  diff -u "backends/lean/Aeneas/Concurrent/$name.lean" "$tmp/$name.lean"
done
(cd backends/lean && lake build Aeneas.Concurrent.PoolEndToEnd --wfail && \
  lake env lean -DwarningAsError=true ../../examples/bounded-pool/Examples.lean)
```

## Read the example

The producer accepts tickets 41 and 42. It returns 43 because the two slots
are full and returns 44 because the sender has closed. Two move closures
capture clones of the same Arc-wrapped mutex and barrier. Each receiver
takes one job while it holds the mutex, releases the guard, then waits for
the other receiver. Ticket 41 is cancelled and 42 is delivered. The parent
collects handles in spawn order. Completion order does not decide vector order.

| First receiver to hold the guard | Handle 0 returns | Handle 1 returns |
| --- | --- | --- |
| 0 | (None, Some(41)) | (Some(42), None) |
| 1 | (Some(42), None) | (None, Some(41)) |

The parent locks the drained queue only after both joins. A third thread
disconnects a separate queue and returns ticket 55. The last example drops
a completed reply for 77. The lost reply and the cancellation are distinct.

## What the proof checks

1. [ConcurrentPool.ml](../../src/ConcurrentPool.ml) reads structured LLBC
   before sequential simplification. It checks the register flow in the
   parent, three closures and three queue methods. The compiler resolves
   type and closure identities, checks the range loop and Vec collector,
   and emits [PoolProgram](../../backends/lean/Aeneas/Concurrent/PoolProgram.lean).
   It passes the five queue functions from that same crate through Aeneas'
   sequential translator. Their generated CoreQueue module must agree with
   the independently built Rust core.
2. [pool_source.py](../../src/concurrent/pool_source.py) independently
   reads the original Charon JSON. It projects calls, moves into calls,
   captures, IDs, literals, drop sites and loop control into
   [PoolSource](../../backends/lean/Aeneas/Concurrent/PoolSource.lean).
   [PoolLayout](../../backends/lean/Aeneas/Concurrent/PoolLayout.lean)
   checks all seven projected blocks. The simulation theorem relates
   their specification in dequeue order to the target that evaluates
   extracted queue operations in mutex acquisition order.
3. [Orchestration](../../backends/lean/Aeneas/Concurrent/Orchestration.lean)
   gives the successful schedule semantics. Logical times are arbitrary
   natural numbers. They encode spawn order, local program order, disjoint
   guard intervals, both arrivals before either post-barrier finish,
   handle consumption order, final probe and cleanup. Serialization
   proves that acquisition order determines dequeue order. After the
   barrier each child computes only on its private job.
4. [PoolCorrespondence](../../backends/lean/Aeneas/Concurrent/PoolCorrespondence.lean)
   constructs both completion orders in QueueProof.Run, then projects to
   Pool.Reach. [PoolEndToEnd](../../backends/lean/Aeneas/Concurrent/PoolEndToEnd.lean)
   connects the independently imported source to this specification.
   The theorem `reports` gives exactly the two rows above and `witnesses`
   constructs schedules for each. `joined_identity` excludes duplicate or
   invented deliveries.

## Test cases

* [tests.rs](tests.rs) exercises the report, full queue and retry, draining
  after close, disconnect with active work, cancellation versus reply loss,
  poison, child panic and failed joins.
* [Examples.lean](Examples.lean) checks legal schedules, overlapping guards,
  early barrier exit, premature join, premature probe and cleanup, corrupted
  source blocks and failed outcomes. The script checks six theorem axiom lists.
* [check_pool.py](check_pool.py) runs both lock orders using test-only gates
  in temporary copies. No sleeps or scheduler luck are needed. It rejects
  twelve unsupported Rust changes, including a guard held across wait,
  missing join, wrong capture, missing write-back and reordered joins.
  Four other variants change a ticket, the cancellation predicate or a
  delivery flag. Each must validate as a new translation and fail the old
  exact report proof. The script also detects changes inside the queue
  module. All proof inputs are regenerated in temporary directories.
* [mutations.sh](mutations.sh) checks that changed FIFO behavior and a
  changed arithmetic helper break their respective Lean proofs.

## Scope and trust

The theorem starts at the imported normal-path observations. The source
semantics specifies this bounded pattern, including FIFO behavior and
the library contracts. It is not a general operational semantics for Rust
or LLBC. The native register grammar assumes the pinned Charon layout,
the crate name pool, a range of two, two Arc captures and a two-party
barrier. Different layouts can be rejected even when equivalent.

Trusted components include rustc, Charon, the two readers' interpretation
of names and places, sequential extraction, and the contracts for Vec
iteration, shared Arc identity, mutex exclusion and visibility, guard drop,
barrier synchronization, and spawn and join. The reader projects away
some local expressions and unwinding details. No successful report is
allowed for a failed unwrap in the model. Native tests exercise actual
poison and join failures. Destructor behavior, scheduler fairness, OS
implementation, arbitrary panic recovery and termination are outside the
proof. A blocked worker can prevent a reply indefinitely.
