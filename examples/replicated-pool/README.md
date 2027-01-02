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
calls and control shapes fail extraction. The driver routines cover the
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

### Byte codecs and RPCs

[wire.rs](wire.rs) is compiled into the executable. The test harness also
translates the same file independently with the standard Lean backend.
[WireProof](../../backends/lean/Aeneas/Concurrent/WireProof.lean) proves
big-endian round trips for all fixed-width fields, the length bound and
alignment check, worker direction and generation checks, and the vote
and recovery predicates.

| Record | Bytes | Fields in order |
|---|---:|---|
| Client request | 9 | opcode, ID, value |
| Peer request | 9 + membership + 4 + payload | opcode, ballot, ordered membership, length, log |
| Peer response | 21 + payload | acknowledgment, promise, accepted ballot, length, log |
| Job | 29 | ID, opcode, value, token, sampled time, deadline |
| UDP | 16 | direction magic, ID, value, generation |
| Snapshot | 2 × (20 + identity + log) | QP01, promise, accepted ballot, identity, log, then a complemented copy |

The peer receiver checks membership, exact reads, lengths and job tags
before touching the voter. Prepare and heartbeat requests cannot carry a
log. A positive accept or heartbeat response must be empty and report the
requested ballot in both terms. A prepare reply must report a lower accepted
ballot. The protocol and on-disk formats remain compatible with the preceding
milestone. Human-readable client responses and local diagnostics are outside
the binary codec proof.

[Transport](../../backends/lean/Aeneas/Concurrent/Transport.lean) checks
the inbound and outbound control paths and models all prefixes of the
extracted persistence sequence. The extractor also checks calls in the
filesystem and RPC adapters, including the actual sync and rename calls.
A successful change creates and writes a pending snapshot, syncs its file,
replaces the vote file, then syncs its parent directory. A failure before
rename retains the previous image. A crash between rename and the directory
barrier may expose either complete image under the storage assumptions.
Only the new image survives after the barrier.

[RoundTrip](../../backends/lean/Aeneas/Concurrent/RoundTrip.lean) proves
that prepare retains the accepted log, accept installs the proposal, and
the validated positive reply agrees with the voter specification.
`tcp_verified` lifts that equivalence through reachable protocol states,
chosen ballots, encoded job replay and the existing pool model. The log
byte arguments and size are parameters of the RPC proof. The scheduling
model still associates each ballot with its unique proposed log. UDP
round trips compose with the existing extracted identity worker proof.

### Assumptions

These are conditional software proofs. The trusted adapters supply exact
framing and byte slicing, the expected membership and identity, matching
request and reply streams, accurate lengths, and the association between a
proposal and its payload. The call checks constrain the adapters but do
not verify every argument of every filesystem or socket call. The model
assumes exclusive writers, durable sync, atomic same-directory rename and
fail-stop errors. It does not model faulty hardware or malicious peers.
The complemented copy detects accidental mismatches and provides no
authentication. The scheduler, clock samples and OS implementations
remain external. Lease deadlines depend on sampled time, and workers
can repeat external side effects.

Use a private trusted network. Membership checks provide no authentication.
Keep the same ordered peer list and a separate persistent directory per ID.
Never recreate a lost voter, reuse an old disk snapshot or change membership
in place. The storage layer requires exclusive file locks, atomic replacement
and durable file and directory sync. It checks a redundant encoding on restart.
The prototype copies the full log, limits it to 65,536 commands including
retries, and has no compaction or membership changes.

## Checks

Run `./check.sh` with the fork's built Aeneas executable, Charon and Lean
toolchains. `--runtime-only` runs Rust tests and eight local process scenarios.
They include fragmented frames, malformed replies, stale ballots, restart
and failover. The Rust tests also exit at four storage cut points. These
simulate process loss while the OS is running. Power loss is modeled in Lean.
The concurrency test checks six overlapping calls per batch against all
legal serial orders, with three batches before failover and three after.
Negative controls include a stale read, a fabricated value and an overwrite.
`--proof-only` builds the proof, checks [examples](Examples.lean), audits
axiom dependencies, regenerates Lean from LLBC and runs extraction and proof
mutations. Run `../durable-pool/check.sh --proof-only` to regenerate and
check the underlying A10 decisions separately.
