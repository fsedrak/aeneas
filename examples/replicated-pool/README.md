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

### Keep a client call pending across failover

Pass the ordered group to the retrying commands. The one-shot commands above
still take a single address.

```sh
"$node" retry-submit "$group" 7 42
"$node" retry-get "$group" 7
```

The first command prints `STORED 7 42` if 42 won. If an earlier submission
won with 13, it prints `STORED 7 13`. The second prints `ABSENT` or
`OK 7 value generation done`. A submission can take effect before the
client loses its reply. A worker can then advance the generation before
the next attempt. The retrying submission therefore reports only the
immutable key and winning value. Use a read for current worker state.

Each attempt opens a separate connection and keeps the original command.
The client cycles through the three addresses and pauses 60 ms once per
cycle. It continues until a valid reply arrives or the process is stopped.
A timeout, disconnect, malformed reply, wrong key or `NO_QUORUM` leaves
the operation pending. An absent row only completes a read. Stopping
the client cannot roll back a vote. After client process loss, resubmit
the same ID and value. The client has no persistent local retry queue.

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

### Retried logical calls and progress

[retry.rs](retry.rs) is the client loop used by both retrying commands.
Aeneas generates [Retry](../../backends/lean/Aeneas/Concurrent/Retry.lean)
from that source. [RetryProof](../../backends/lean/Aeneas/Concurrent/RetryProof.lean)
checks the observed result, original key and value, rotation, and the
first successful return after a finite prefix of failed exchanges.
`minority` rules out a successful round with fewer than two live voters.

[ClientRefinement](../../backends/lean/Aeneas/Concurrent/ClientRefinement.lean)
derives the timed schedule from durable events, invocation times, delayed
vote receipts, the client gate and the earlier `IOAccepted` replay witness.
A dropped message, timeout, crash or restart leaves durable history intact.
If a vote survived before a crash, its event precedes the lost reply.
Lost replies can therefore leave chosen operations in the history.

`safety` proves linearizability of the attempts and of the logical calls
represented by those attempts. Each client process invocation gets its
own logical ID in the proof. Different submissions for the same key stay
distinct. `compact` retains the first serialized submission per invocation,
drops unanswered reads and keeps the successful read. Replaying the
compacted sequence gives the same disk. Each completed response agrees
with the sequential model and operations that do not overlap keep their
real-time order. A retry can consume another log slot. The proof concerns
observable state and does not bound physical executions or worker effects.

`progress` combines eventual election with a stable service window.
After the election sample the rotating client reaches the available
leader in at most three attempts, counting that sample as the first.
The model indexes polls and client opportunities together. This is an
attempt bound, with no wall-clock deadline. The leader must have a fresh
ballot, enough log space, a responsive durable majority including the
candidate and a working request and response path when contacted.
The client must keep running, and each failed attempt must return.
An indefinite partition, repeated crashes, a stalled peer, exhausted
ballots or a full log can prevent completion. Safety needs no recovery
deadline.

`client_end_to_end` links the extracted retry result to its completed
ballot, the real-time logical history and the corresponding worker-pool
disk. The execution contract supplies accurate voter identity and timing,
the actual RPC and persisted snapshot evidence, and faithful recording of
the first delivered response. Diagnostic status and eventual
execution of external worker effects are outside this client theorem.

### Client command and response parsing

Both client paths use [cli.rs](cli.rs). Aeneas translates the byte parsers
to [Cli](../../backends/lean/Aeneas/Concurrent/Cli.lean).
[CliProof](../../backends/lean/Aeneas/Concurrent/CliProof.lean) proves
`request_eq` and `response_eq` for arbitrary byte slices, including rejection.
The reference grammar consumes literal prefixes and accumulates decimal
digits using natural numbers. It checks the bounds before narrowing.

* `status` takes one endpoint. `get` takes an endpoint and key. `submit`
  also takes a value. The two `retry-` commands take a peer group instead
  of one endpoint. Key and value are decimal u32 tokens. Leading zeros and
  one initial plus sign are allowed.
* Replies are limited to 256 bytes, with single ASCII spaces and exactly
  one final LF. A data reply is `OK key value generation true` or the same
  line ending in `false`. All three numbers must be unsigned decimal u32
  digits and the key must match. Only reads accept `ABSENT`.
* `NO_QUORUM` ends a one-shot data command with exit code 3. Invalid data
  produces an error without printing the received bytes. Either outcome
  leaves a retrying call pending. Status accepts `leader` or `follower`
  followed by three decimal u64 fields. The accepted ballot cannot exceed
  the promised ballot and the log can contain at most 65,536 entries.

`request_roundtrip` composes parsing with the extracted nine-byte encoder
and decoder. `single_eq` relates one exchange to the grammar. `parsed_eq`
lifts that result to the retry interface for arbitrary transport state and
response buffers, including I/O failure. `cli_end_to_end` proves that a
valid retry command returns the logical history's answer and the same view
of the durable worker model under the execution and progress assumptions
above. A correctly formatted reply alone cannot establish a quorum.

### Endpoint selection, dispatch and stdout

[EndpointProof](../../backends/lean/Aeneas/Concurrent/EndpointProof.lean)
specifies numeric endpoints. The client accepts dotted decimal IPv4 and
bracketed IPv6, including a single compressed gap, a final IPv4 pair and
an optional numeric scope ID. An IPv6 address has eight 16-bit slots.
Each step shifts the words before the gap left, appending words after
the gap on the right. An embedded IPv4 address consumes two slots.
Ports are decimal u16 values. Hostnames and named interfaces are rejected.

One-shot commands take one address. Retrying commands require exactly
three distinct addresses with nonzero ports and specified IPs. Equality
uses the family, address bits, scope and port, so alternative spellings
of the same endpoint cannot fill two slots. Peer indices 0, 1 and 2 select
the endpoints in argument order. Other indices produce no destination.
The 60 ms backoff remains part of the runtime.

[ConsoleProof](../../backends/lean/Aeneas/Concurrent/ConsoleProof.lean)
models the byte sink by appending to a list. It proves decimal conversion
by division by ten for arbitrary u64 values, and checks literal bytes,
field order, spaces, flags, final LF and exit status. A completed retry
write prints `STORED key winner`, even if the submitted value differed.
A one-shot write prints the complete `OK` row.

[CommandProof](../../backends/lean/Aeneas/Concurrent/CommandProof.lean)
connects the extracted `dispatch` and `invoke` to the RPC and retry
operations through a driver interface. `invoked_eq` proves agreement
with the Lean command model for arbitrary input slices and network
outcomes. Invalid commands and failed one-shot calls produce exit
status 1 with empty stdout. `command_end_to_end` links the output bytes
and successful exit of a retrying call to its linearization and the
corresponding durable row under the same assumptions as
`client_end_to_end`.

### Concrete client adapters

The executable uses [bridge.rs](bridge.rs) for the driver, retry exchange,
socket conversion and vector sink. [bindings.rs](bindings.rs) groups those
adapters with the CLI, retry, wire, framing, I/O and TCP modules used by the binary.
Charon includes the Rust `core::net` implementations. The regeneration
script links the [generated adapters](../../backends/lean/Aeneas/Concurrent/Bindings.lean)
to the separately extracted CLI, retry, wire, framing and I/O declarations by source
module, rejecting unknown declarations and incomplete extractions.

* [SocketProof](../../backends/lean/Aeneas/Concurrent/SocketProof.lean)
  proves that converting any successfully parsed endpoint to a Rust
  socket and decoding its octets returns the original address. IPv4
  addresses fit in 32 bits. IPv6 retains the scope ID and sets flow
  information to zero. Both forms preserve the port and use network order.
* [SinkProof](../../backends/lean/Aeneas/Concurrent/SinkProof.lean)
  verifies the actual `Vec<u8>` push implementation of the sink against
  list append in the Aeneas vector model. The proof preserves existing
  bytes, checks the size bound and shows each possible formatted result
  fits in 80 bytes, even for maximal unsigned values.
* [BridgeProof](../../backends/lean/Aeneas/Concurrent/BridgeProof.lean)
  relates the concrete exchange to the model on every peer index.
  `invalid_input` and `one_shot` cover rejection and one-shot calls.
  `retried` lifts any finite attempt trace ending in an observation through
  the concrete driver. `concrete_end_to_end` proves linearizability, conditional
  completion and exact vector contents for retrying commands under the
  execution and progress assumptions above.

### Client TCP channel

The executable and Aeneas both use [tcp.rs](tcp.rs).
[TcpProof](../../backends/lean/Aeneas/Concurrent/TcpProof.lean) models a
session as a finite trace of primitive operations. `session_eq` proves that
the extracted exchange produces the specified reply and final device state.
It requests a 2,000 ms connect timeout, then 5,000 ms each for reads and
writes, then TCP_NODELAY. A failed configuration stops the exchange.
Every successful connect ends in release, including on failure.

The client handles short writes and interruptions, shuts down the write
half after all nine bytes and reads through EOF. A read failure discards
even a syntactically complete line. A 257th byte fails the exchange.
`once` covers one-shot output and exit codes. Retries pause for 60 ms
immediately before peer index 2 in each rotation. `waits_eq` gives the
requested sleep time for n attempts as `60 * floor(n / 3)` milliseconds.

`Physical` relates the primitive trace of each attempted RPC to the raw
network model at the same address and packet. Sleep can change device
state. Under this relation, the recorded history, stable election and
successful communication window, `tcp_end_to_end` proves linearizability,
conditional completion, exit status and exact output bytes matching the
durable row. The endpoint order must identify the intended voters.

[native.rs](native.rs) binds the primitives to Rust std and [port.rs](port.rs).
The LLBC checks inspect direct call targets. They do not prove Rust std,
kernel behavior or elapsed time. The timeouts apply per operation, so a
slow peer can keep an exchange open. Progress assumes finite I/O traces.
OS argument collection, allocation, scheduling, stderr, the final stdout
write and process exit remain outside the proof. The administrative
commands `init`, `serve` and `worker` have separate argument handling.

### Server TCP listener and request handling

The distributed backend extracts the unbounded `listen_loop` in
[node.rs](node.rs) as a control path with a back edge. The ordinary Lean
backend translates [server.rs](server.rs) through [ingress.rs](ingress.rs)
into [Ingress](../../backends/lean/Aeneas/Concurrent/Ingress.lean).
[IngressProof](../../backends/lean/Aeneas/Concurrent/IngressProof.lean)
connects the two extractions.

* `Driver.tcp` checks each branch of the loop. `Ingress.listener` proves
  that for any finite sequence of accept outcomes, the list of sockets
  handed to spawn is exactly the successful accepts in order. The pending
  slot ends empty. Failed accepts retry immediately.
* `serve_eq` covers both 200 ms socket timeouts, TCP_NODELAY and the
  read loop. Setup stops at the first error. Interrupted reads retry.
  Read failure or overflow rejects the request without invoking a handler.
  The cap is 13 bytes plus the membership length plus 65,536 records of
  29 bytes each, assuming that total fits in usize.
* `client_route` and `enqueue` recover the exact opcode, key and value
  from a nine-byte request after EOF. Only opcodes 10 through 12 reach
  the client queue. Other widths require the peer header, matching
  membership and length field. `reject_peer` rules out a callback if
  that decomposition is impossible. The peer callback checks the body,
  including log tags, before invoking the voter.
* `server_end_to_end` selects a dispatched connection carrying a legal
  accept proposal, identifies its decoded ballot and serialized log,
  and connects the transaction to the existing equivalence for reachable
  states, chosen ballots and recovery. The post-vote continuation can
  report a failed reply even after installation.

### Native peer callback

The live server calls the `Connection` implementation in [peer.rs](peer.rs).
[Callback](../../backends/lean/Aeneas/Concurrent/Callback.lean) contains its
Aeneas translation. The extraction harness combines the same server, wire,
framing and I/O sources with the executable's `advance` function.
[PeerProof](../../backends/lean/Aeneas/Concurrent/PeerProof.lean) checks
that decision against the distributed extraction and proves the callback
contract used by the generic server theorem.

* `decoded`, `malformed`, `invalid_tag` and `tags_ok` check decoding, declared
  length, size and the tag loop over serialized entries. `ignored` and
  `blocked` show that failed decoding or admission leaves state unchanged.
* `accept`, `prepare`, `refused` and `ping` give the decision, resulting
  image, contact count and lock state for each voter branch. Only a
  successful prepare includes the stored log. The guard is released before
  socket writes. `exchange` connects these results to the request echo,
  response header, returned log and extracted transmit loop.
* `handles` derives `Ingress.Handles` for a legal accept from the callback
  and the existing `Transport.save` model. `native_end_to_end` instantiates
  the listener proof with this result. It takes no transaction contract as
  input. For a dispatched socket carrying a serialized proposal at a
  permitted positive ballot, it connects the installed log and reply to
  the existing equivalence for reachability, chosen ballots and recovery.
  Acceptance by one voter alone does not establish a quorum.
* `writes` and `reply_io` preserve the installed image across a finite
  sequence of writes and shutdown. A failed reply may expose a prefix.
  Successful transmission outputs the exact echoed request and acknowledgment.

The Lean device models one critical section at a time. It uses the voter
image at lock acquisition, an initially free guard, the existing successful
durable-save semantics and a counter for contact refreshes. The native
adapter in [node.rs](node.rs) binds these operations to a mutex, the store,
the clock and a socket. The compiler checks primitive call targets and
tracks the terms and log passed to storage through copies and reborrows.
OS synchronization, scheduling, physical durability, time, allocation and
the behavior of the Rust standard library remain external. Crash cuts are
covered separately by the storage model. The listener assumes
finite I/O traces and successful thread creation. Per-operation timeouts
allow a slow sender to keep a handler busy. There is no listener timeout
or worker admission limit.

### Concurrent peer callbacks

[PeerInterleaving](../../backends/lean/Aeneas/Concurrent/PeerInterleaving.lean)
checks arbitrary finite schedules of admitted peer calls sharing one voter.
Each invocation has a fresh ID and private socket. For example, a prepare
can snapshot log A, unlock and write a single byte. Another thread can then
accept log B and finish its reply. The prepare still returns A, and failure
of its remaining writes leaves B installed.

* `recorded` runs the extracted Rust `respond` with a recording device. It
  proves a single lock/unlock pair enclosing the expected effects, including
  on refusal. `responds` proves the result with the stateful storage device.
  `callback` connects both to the complete extracted peer exchange.
* `Step` schedules arrivals, acquisitions, individual effects, releases
  and reply completions. `any_waiter` constructs a critical section for
  any contender. `delayed_reply` permits an older reply to finish while
  another thread owns the guard. Private writes are grouped by connection
  and observed at completion. The socket model supplies partial writes,
  interruptions, failure and shutdown. Decode and admission failures are
  omitted as unchanged-state steps using `ignored` and `blocked`.
* `arbitrary_prefix` orders the votes at mutex acquisition. While a thread
  is paused inside the guard, the projected voter includes its remaining
  effects. `end_to_end` proves that whenever the guard is free the actual
  voter equals serial replay, each completion agrees with the extracted
  callback at its own acquisition state and at most one accept wins per
  ballot. `winner` tracks the winning bytes until superseded. `recovery`
  connects a still-current serialized proposal to worker replay given
  protocol reachability and quorum evidence.

This is a safety proof at the device boundary. It assumes mutex exclusion,
private sockets, successful persistence and no other writers to this voter
during the history. It does not cover crashes within a guard, concurrent
local coordinator updates, OS scheduling, fairness or eventual completion.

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
is checked separately after decoding its header. The separate CLI proof checks the text
reply after reassembly.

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
toolchains. `--runtime-only` runs 45 Rust tests and 17 local process scenarios.
Peer tests use the real store with scripted writes and shutdown. They
check malformed packets and tags, prepare, accept, stale and duplicate
ballots, heartbeats, every split of a heartbeat reply, and restart after
lost acknowledgments. A 16-thread mixed race records acquisition order
and checks every reply, contact and recovered log against serial replay.
A barrier forces an old snapshot to finish or fail after a newer vote.
Eight loopback clients compete at one ballot and check the winner after
restart. Two Rust mutations split the guard or duplicate the snapshot.
Six Lean mutations test lock theft, premature replies, rollback, skipped
effects, incorrect snapshots and missing contact refreshes. The peer suite changes
16 callback behaviors and eight native bindings or storage operands.
It also checks that skipping the RPC or replying before voting fails.
Server tests enumerate all 256 eight-attempt accept/error sequences and all
256 client opcodes. They split frames, interrupt reads, fail each option,
exercise failed handoffs and check the exact frame limit and one byte over.
A loopback scenario holds four incomplete exchanges open, checks that an
unclosed submit never commits, then submits a fragmented request successfully.
The listener and handler checks reject 13 server proof mutations, five
native call changes and three loop control mutations.
Scripted TCP tests cover each setup failure, all short request splits,
failed shutdown, interrupted transfers, 255–257 byte replies and retries
after a valid line followed by a read failure. Loopback tests check the
socket options, read timeout with withheld EOF and third-peer delay.
Thirteen proof mutations change setup, release, framing, failure handling
and backoff. Three native mutations change units or the socket setter.
Concrete-driver tests inject zero through eighteen failed attempts before a
successful read or write. They check socket addresses, request bytes, pause
positions, invalid routes, nonempty vector prefixes and all 256 byte values.
Fourteen adapter mutations cover address endianness, port, scope, key and
route changes, altered retry results, lost errors and corrupt sink writes.
The CLI loopback scenario checks exact request bytes, output and exit codes.
Parser tests cover every truncation of representative rows, every opcode,
numeric limits, malformed separators, wrong keys and trailing data.
Endpoint tests compare the parser with Rust socket addresses, vary the
position and size of IPv6 gaps, and check malformed literals, scope IDs,
port overflow and duplicate peers. Output tests compare exact bytes and
exit codes across numeric boundaries. Seventeen additional mutations
exercise endpoint decoding, routing, dispatch, invocation and printing.
Twelve parser mutations change arity, retry selection, opcode, decimal
arithmetic, overflow checks, key matching, allowed reply kinds, length,
status order, newline handling and empty input.
Four retry scenarios cover minority and total outages, competing calls
across crashes before and after quorum choice, and malformed peer replies.
The history checker uses one invocation interval per retrying process.
A scripted exchange checks all three leader locations, reads and writes
after 0 through 128 failures. Nine client mutations check peer rotation,
request identity, result fields, rejection paths and premature exit.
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
