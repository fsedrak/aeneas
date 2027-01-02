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
rustc --edition 2021 --crate-type lib ../durable-pool/durable.rs -o "$work/libdurable.rlib"
rustc --edition 2021 --crate-type lib replica.rs -o "$work/libreplica.rlib"
rustc --edition 2021 node.rs --extern durable="$work/libdurable.rlib" \
  --extern replica="$work/libreplica.rlib" -o "$work/node"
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
and may be stale. A `get` requires fresh majority confirmation.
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

The proof assumes honest peers, correct message identity and decoding,
one owner per ballot, atomic durable storage, and the event ordering
specified by the Lean trace. The Rust TCP driver, scheduler, codecs,
file operations and clocks are outside extraction. The process tests
exercise these assumptions. There is no proof of eventual election,
wall-clock lease timing, client linearizability or exactly-once external
side effects. Lease checks use sampled coordinator timestamps. Workers
may run a job repeatedly.

Use a private trusted network. Membership checks provide no authentication.
Keep the same ordered peer list and a separate persistent directory per ID.
Never recreate a lost voter, reuse an old disk snapshot or change membership
in place. The storage layer requires exclusive file locks, atomic replacement
and durable file and directory sync. It checks a redundant encoding on restart.
The prototype copies the full log, limits it to 65,536 commands including
retries, and has no compaction or membership changes.

## Checks

Run `./check.sh` with the fork's built Aeneas executable, Charon and Lean
toolchains. `--runtime-only` runs Rust tests and five local process scenarios.
`--proof-only` builds the proof, checks [examples](Examples.lean), audits
axiom dependencies, regenerates Lean from LLBC and runs extraction and proof
mutations. Run `../durable-pool/check.sh --proof-only` to regenerate and
check the underlying A10 decisions separately.
