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
| Peer request | 9 + identity + 4 + payload | opcode, ballot, membership and destination, length, log |
| Peer response | request size + 21 + payload | exact request echo, acknowledgment, promise, accepted ballot, length, log |
| Job | 29 | ID, opcode, value, token, sampled time, deadline |
| UDP | 16 | direction magic, ID, value, generation |
| Snapshot | 2 × (20 + identity + log) | QP01, promise, accepted ballot, identity, log, then a complemented copy |

**Upgrade all peers and clients together.** The v2 TCP protocol uses one
exchange per connection. Each sender writes the complete message and shuts
down its write half. The receiver reads up to 8 KiB at a time until EOF.
A read error, timeout or overflow discards the accumulated bytes. Timeouts
apply per read. There is no overall completion deadline. The CLI uses this
handshake too. The snapshot format and disk identity are unchanged.

The peer identity consists of `v2|`, the ordered address list in Rust debug
format, `|` and the destination voter index as one byte. The receiver checks
identity, declared length, alignment and job tags before voting. Prepare and
heartbeat requests carry no log. The reply echoes the entire request before
the response header. This costs one extra copy of the proposed log on the
wire for accept, and binds the reply to every request byte without hashing.
A positive accept or heartbeat has an empty response body and reports the
requested ballot in both terms. A positive prepare reports a lower accepted
ballot. Each log is bounded by 1,900,544 bytes.

[framing.rs](framing.rs) supplies the executable's buffer, slice and matching
operations. Aeneas translates it to [Framing](../../backends/lean/Aeneas/Concurrent/Framing.lean).
The distributed backend extracts the read loop and EOF gate into ReplicaProgram.
[StreamProof](../../backends/lean/Aeneas/Concurrent/StreamProof.lean) proves
bounded reassembly for arbitrary chunk boundaries, exact encoding, and
necessary and sufficient byte layouts for successful parsing. Payload length
is checked separately after decoding its header. Human-readable CLI replies
and diagnostics are outside the binary proof.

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
chosen ballots, encoded job replay and the existing pool model. UDP
round trips compose with the existing extracted identity worker proof.

[ReplicaStream](../../backends/lean/Aeneas/Concurrent/ReplicaStream.lean)
composes both directions over independent ordered partitions.
`framed_prepare` shows that a successful prepare returns the existing log.
`framed_verified` relates an eligible accept carrying the serialization of a
chosen log to the model's reachability, choice and replay result. It checks
the parsed bytes installed by the transaction, the associated acknowledgment
and the recovered disk. This theorem assumes a legal, bounded proposal and
room for both frames. It does not establish network delivery or liveness.

### Partial I/O and failures

[port.rs](port.rs) connects TCP streams and snapshot files to the same
[adapter loops](adapters.rs). Aeneas translates the latter into
[Adapters](../../backends/lean/Aeneas/Concurrent/Adapters.lean). The
distributed backend checks the primitive calls and their result branches
in LLBC, including the write half-close, EOF latch, publication marker
and fail-stop check. It lowers the bounded read loop and the five
conditional storage operations into ReplicaProgram.

[AdapterProof](../../backends/lean/Aeneas/Concurrent/AdapterProof.lean)
relates finite sequences of device outcomes to the extracted code.

| Outcome | Behavior checked in Lean |
|---|---|
| Short write | Emit the reported prefix and offer only the remaining bytes on the next call. |
| Interrupted read or write | Retry without consuming bytes. |
| Zero or impossible write count, or hard error | Stop writing. A failed write cannot trigger socket shutdown or snapshot publication. |
| Failed write half-close | Report failure even if all bytes were written. |
| Read error or overflow | Discard the partial buffer. Only EOF can release a complete frame. |
| Short snapshot at EOF | Reject if the recovered length differs from the recorded file length. |
| Failure at any publication stage | Suppress the reply. A successful rename followed by failed directory sync leaves durability uncertain. |
| UDP receive | Require a 16-byte datagram from a member. Datagram sends remain best effort. |

For example, a five-byte write with outcomes `2, Interrupted, 1, 2`
offers slices of lengths 5, 3, 3 and 2. A zero result on the third
attempt leaves two bytes written and reports failure. A failed send
does not establish whether the peer has already acted.

`io_prepare` checks preservation of the accepted log during a promise.
`io_verified` relates the completed accept, including the serialized
snapshot and associated reply, to all five successful publication
operations and the existing chosen-log and worker-pool model.
`failure_atomic` describes the possible restart images and `restart`
checks exact readback given stable persisted bytes. A failed publication
panics before a vote can return. The live store must be discarded and
reopened. The wire protocol and snapshot format are unchanged from v2.

### Assumptions

The successful RPC theorems assume finite successful primitive schedules
in both directions for the supplied channels and ordered delivery on the
intended dedicated connection. The failure lemmas cover finite error
traces separately. Unbounded interruptions or stalled peers can prevent
completion. The OS and standard library supply the actual bytes, counts,
error kinds, EOF, metadata and socket and file handles. The code that
selects paths, membership, snapshot serialization and voter state must
provide the inputs specified by the theorems. Identical requests on
different connections have identical echoes. An echo provides no protection
against a malicious peer. The scheduler associates each ballot with its
unique proposal. The LLBC call checks constrain the adapters but do not
verify every argument of every filesystem or socket call. The model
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
toolchains. `--runtime-only` runs Rust tests and nine local process scenarios.
They cover mismatched echoes, a withheld EOF, a multi-read log, malformed
replies, stale ballots, restart and failover. Rust tests vary both split points
of small frames and exercise truncation, trailing bytes and byte corruption. The Rust tests also exit at four storage cut points. These
simulate process loss while the OS is running. Power loss is modeled in Lean.
The concurrency test checks six overlapping calls per batch against all
legal serial orders, with three batches before failover and three after.
Negative controls include a stale read, a fabricated value and an overwrite.
`--proof-only` builds the proof, checks [examples](Examples.lean), audits
axiom dependencies, regenerates Lean from LLBC and runs extraction and proof
mutations. The deterministic I/O tests vary write and read sizes from one
byte through the full buffer, inject interruptions and failures at every
offset, and check shutdown and all five publication failures. Mutation
tests also change primitive result handling, retry behavior, EOF and the
publication marker. Run `../durable-pool/check.sh --proof-only` to regenerate and
check the underlying A10 decisions separately.
