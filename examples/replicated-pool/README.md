# A9 replicated job coordinator

Three fixed Rust coordinator processes share one ordered history of
[durable jobs](../durable-pool/README.md). Two distinct voters must persist
the same proposal before the leader can acknowledge a submission or send
a lease to a worker. One surviving process alone cannot serve reads or writes.

## Try a local failover

Use the checkout's Rust toolchain with file locking support. From this
directory, in a shell with four free loopback ports, run the following.

```sh
work=$(mktemp -d)
rustc --edition 2021 replica.rs -o "$work/node"
node="$work/node"
group=127.0.0.1:43100,127.0.0.1:43101,127.0.0.1:43102
worker=127.0.0.1:43103
for i in 0 1 2
do
  "$node" init "$i" "$group" "$work/$i"
  "$node" serve "$i" "$group" "$work/$i" "$worker" 2000 &
  echo $! > "$work/pid$i"
done
"$node" worker "$worker" "$group" &
echo $! > "$work/worker"
sleep 2
for i in 0 1 2
do
  echo "$i $("$node" status 127.0.0.1:4310$i)"
done
```

Use the reported leader ID for `i`. After stopping it, find the new leader
on one of the two remaining ports. For example, if 0 led first and 1 wins
the next election, run these commands.

```sh
"$node" submit 127.0.0.1:43100 7 42
kill "$(cat "$work/pid0")"
sleep 2
"$node" status 127.0.0.1:43101
"$node" get 127.0.0.1:43101 7
"$node" submit 127.0.0.1:43101 7 99
"$node" serve 0 "$group" "$work/0" "$worker" 2000 &
echo $! > "$work/pid0"
# When finished, stop the four processes.
kill "$(cat "$work/worker")" "$(cat "$work/pid0")" "$(cat "$work/pid1")" "$(cat "$work/pid2")"
```

The response contains ID, original value, lease generation and completion
flag. Retrying 7 keeps 42. A timeout or `NO_QUORUM` (exit 3) leaves the
outcome uncertain. Retry with the same ID. Local `status` is diagnostic
and may be stale. Each successful `get` now runs both quorum
phases, with no additional job entry. This costs two peer scans and
durable votes. It gives reads the same ordering point as writes, even if
the leader has just recovered a previously unacknowledged command.
Omit the worker list for storage-only runs or pass comma-separated
worker addresses and a positive lease duration in milliseconds.

## Protocol and proof

[The candidate loop](node.rs) runs a Paxos-style round for every election,
repair and command. A ballot's remainder modulo three identifies its
owner. Each candidate starts above its highest observed or persisted ballot.
It collects promises, takes the highest accepted full log, optionally appends
one command and accepts locally before asking followers to accept. A new
leader first commits a recovery round. A minority proposal may disappear
or be adopted. A majority proposal survives even if its leader died before
sending the client reply. Heartbeats and staggered timeouts drive re-election.

[The LLBC projection](../../src/Quorum.ml) checks the origins and order of
the load, decision, persistence and reply in [vote](replica.rs). Aeneas
translates the Rust term transition, quorum predicate and log comparison
to Lean. The proof uses the A10 Rust decision for job replay.

* [ReplicaIR](../../backends/lean/Aeneas/Concurrent/ReplicaIR.lean)
  proves the extracted decisions agree with the specification and no
  acknowledgment is visible at the storage barrier.
* [ReplicaProof](../../backends/lean/Aeneas/Concurrent/ReplicaProof.lean)
  proves delayed promise validity, quorum intersection, highest-log
  selection and preservation of chosen logs. If a lower ballot could
  still win, any higher proposal must already extend it. A higher prepare
  quorum blocks a fresh lower-ballot read quorum.
* [ReplicaEndToEnd](../../backends/lean/Aeneas/Concurrent/ReplicaEndToEnd.lean)
  proves simulation for arbitrary finite protocol traces. `publish` connects
  distinct durable acknowledgments to model replay and the original pool's
  accepted, pending and completed IDs. `across_restarts` proves prefix
  preservation between successive states. `failover` preserves completed rows.

## Driver extraction and guarantees

The binary and Charon both use `replica.rs` as their crate root. The
`-distributed` pass follows the mutable context through LLBC reborrows,
checks the local callee and switch operand, and emits both branches,
returns, loop back edges and breaks in
[ReplicaProgram](../../backends/lean/Aeneas/Concurrent/ReplicaProgram.lean).
The supported fragment uses one mutable context per routine. Unrecognized
calls and control shapes fail extraction. The nine routines cover the
TCP listener, UDP worker, coordinator inbox, heartbeat, election poll,
prepare and accept scans, campaign and client gate.

### Eventual election

[Driver](../../backends/lean/Aeneas/Concurrent/Driver.lean) evaluates the
extracted control paths. `eventual_election` proves a leader is observed
at or after stabilization under the explicit `Stable` contract. A candidate
keeps polling, its timer advances between attempts and a fixed live majority
including the candidate responds. There is a quiet interval without a
competing proposer. A failed scan feeds observed promises back into the
next ballot floor. Ballots must have space to advance and successful
installation must be visible at the next poll. The retry proof allows the
first attempt to encounter stale ballot information. Elections can stall
under persistent interference or loss of a majority.

### Linearizable reads and submissions

[Linearizable](../../backends/lean/Aeneas/Concurrent/Linearizable.lean)
builds a sequential execution from the longest completed prefix. Each
invocation gets a unique ballot tag, so duplicate job IDs remain distinct
calls. Ordered tags support concurrent calls, background leases and replies,
and pending commands that a later leader adopts. A read tag has no effect
on the job store. Every completed call returns the row at its own prefix.
The response on the wire omits the expiry field.

[Timed](../../backends/lean/Aeneas/Concurrent/Timed.lean) proves
`client_linearizability` for finite `Schedule` histories. Prepare events
occur after invocation. Successful replies pass the extracted client gate
using a majority of durable acknowledgments. Intersection with a later
prepare quorum forces increasing ballots between non-overlapping calls.
`erasure` relates the tagged execution to the physical command log.
Transport errors and timeouts are indeterminate outcomes, modeled as pending
calls. Diagnostic `status` is excluded.

### Assumptions

The control-flow extraction treats operations on a context as effects.
Their implementations still supply the I/O contracts. These include
correct peer identity, codecs, RPC results, scan cursor advancement,
ballot allocation, clock samples, worker dispatch, atomic disk writes,
matching a reply to its invocation and reading back the committed log.
The proofs assume these effects produce the described schedules.
There is no verification of OS sockets, scheduling, filesystem behavior,
wall-clock lease deadlines or exactly-once external side effects.

Use a private trusted network. Membership checks provide no authentication.
Keep the same ordered peer list and a separate persistent directory per ID.
Never recreate a lost voter, reuse an old disk snapshot or change membership
in place. The storage layer requires exclusive file locks, atomic replacement
and durable file and directory sync. It checks a redundant encoding on restart.
The prototype copies the full log, limits it to 65,536 commands including
retries, and has no compaction or membership changes.

## Checks

Run `./check.sh` with the fork's built Aeneas executable, Charon and Lean
toolchains. `--runtime-only` runs Rust tests and six local process scenarios.
The concurrency test checks six overlapping calls per batch against all
legal serial orders, with three batches before failover and three after.
Negative controls include a stale read, a fabricated value and an overwrite.
`--proof-only` builds the proof, checks [examples](Examples.lean), audits
axiom dependencies, regenerates Lean from LLBC and runs extraction and proof
mutations. Run `../durable-pool/check.sh --proof-only` to regenerate and
check the underlying A10 decisions separately.
