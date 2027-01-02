# Durable UDP jobs

This A10 example runs one coordinator and any positive number of stateless
workers as separate processes. The coordinator leases a job to one peer at
a time. A lost datagram, disconnected peer or worker crash leaves the job
pending. On expiry the coordinator increments the generation and rotates to
the next peer. The [Rust worker](durable.rs) returns the job ID, payload and
generation unchanged, as in the earlier identity-worker example.

## Run locally

Use the Rust toolchain from this checkout (with stable File locking support).
Run these commands from this directory in one shell. Use an empty, private
state directory and unused loopback addresses.

```sh
work=$(mktemp -d)
mkdir "$work/state"
rustc --edition 2021 --crate-type lib durable.rs -o "$work/libdurable.rlib"
rustc --edition 2021 node.rs --extern durable="$work/libdurable.rlib" -o "$work/node"
"$work/node" submit "$work/state" 7 42
"$work/node" submit "$work/state" 7 99
"$work/node" worker 127.0.0.1:41001 127.0.0.1:41000 &
worker=$!
"$work/node" coordinator "$work/state" 127.0.0.1:41000 1000 127.0.0.1:41001
"$work/node" status "$work/state"
kill "$worker"
```

The status columns are ID, original payload, last generation and completion
flag. A successful first lease prints `7 42 1 true`. The second submission
cannot overwrite 42. Add worker addresses to the coordinator command for
more peers. Each worker takes its own bind address and the coordinator's
exact address. Lease duration is in milliseconds.

Submit jobs before starting the coordinator. It locks the state directory
for the run and exits when all known jobs are complete. To recover, restart
it against the same directory and addresses. It skips completed jobs and
waits for outstanding leases to expire. A generation cannot wrap. Exhaustion
of a generation counter or a clock overflow stops the process. The
coordinator needs a usable clock, available generations and eventual
delivery for progress. It can wait indefinitely during a partition.

## Crash and message semantics

[transport.rs](transport.rs) stores one snapshot per job. Each snapshot
includes a version, ID, payload, generation, expiry and completion bit.
The original job is the result of the identity computation. Complemented
bytes catch simple corruption. Malformed committed snapshots fail closed.

For a changed record the coordinator writes a temporary file in the same
directory, syncs the file, atomically renames it, and syncs the directory.
Only then may it dispatch a lease. A restart acquires the writer lock,
syncs the directory and reads the committed files. An unrenamed temporary
file is ignored. An interruption between rename and directory sync can
leave either adjacent committed state after a machine failure, with no
transmission yet. The process-exit tests see the renamed file at this cut.

| Event | Durable result |
|---|---|
| Submission repeated with another payload | First accepted payload stays |
| Lease persisted, coordinator exits before send | Reassign after expiry |
| Result lost or worker disappears | Reassign after expiry |
| Old reply arrives during a newer lease | Reject stale generation |
| Reply arrives exactly at expiry | Reject expired lease |
| Completion persisted before restart | Skip the job, even on duplicate replies |

The datagrams are 16 bytes with a request or response tag, followed by
three big-endian u32 fields. Receivers check the frame, source address and
port. Use trusted networks and a private local filesystem. The protocol
does not authenticate peers, tolerate malicious storage changes or
replicate the coordinator. Keep the same state directory for an ID
namespace. Deleting records or reusing an empty directory with delayed
old packets defeats the generation history.

## A9 extraction and proof scope

The new [native pass](../../src/Durable.ml) follows typed LLBC operands
through copies, borrows and projections. It checks the handler's key,
event, decision, persistence argument and conditional transmission.
The pure coordinator transition and worker response are translated
together by ordinary Aeneas. The generated effect program runs in
[DurableIR](../../backends/lean/Aeneas/Concurrent/DurableIR.lean), which
models volatile state separately from the committed record.

* [DurableProof](../../backends/lean/Aeneas/Concurrent/DurableProof.lean)
  proves the extracted decision and effect ordering against an independent
  specification of submission, expiry, fencing and completion.
* [Network](../../backends/lean/Aeneas/Concurrent/Network.lean) permits
  delay, loss, duplicates, arbitrary delivery order, partitions, restart
  and crashes on either side of the persistence boundary. The same
  scheduler drives extracted and specification endpoints.
* [DurableChannel](../../backends/lean/Aeneas/Concurrent/DurableChannel.lean)
  projects the durable ID table into the existing Channel model. Submission
  is a send followed immediately by a take into the active set. Capacity
  one suffices for this admission step. Re-leasing retains the reservation,
  and a valid completion finishes it. Each ID appears at most once.
* [DurableEndToEnd](../../backends/lean/Aeneas/Concurrent/DurableEndToEnd.lean)
  proves equality for every finite action schedule and correspondence
  with a reachable Channel state. It proves immutable completion, monotone
  generations, payload preservation and rejection of stale replies.
  Recovery is constructive given a valid fresh lease, restored connectivity
  and delivery before the deadline.

The proof starts at the extracted Rust functions and LLBC effect program.
It assumes correct lowering, an exclusive writer, atomic per-record
persistence, and the modeled socket, clock and storage behavior. The
filesystem, binary codec, polling loop, OS and compiler are outside the
Lean proof. The worker can execute repeatedly. The once-per-ID guarantee
covers the durable completion record. External side effects need their own
idempotency mechanism. This separate example retries by lease expiry. The
[supervised pool](../recovery-pool) still provides bounded local retries.

## Reproduce the checks

With the checkout's OCaml environment, pinned Charon and matching nightly,
Python 3.9+, rustfmt and the [Lean backend](../../backends/lean), run from
the repository root

```sh
(cd src && dune build main.exe)
examples/durable-pool/check.sh
```

Use `--runtime-only` for filesystem and loopback tests or `--proof-only`
for Lean, regeneration and mutation tests. The [Rust tests](runtime.rs)
exercise 600 individual lease and reply decisions, exclusive locking,
corrupt snapshots, duplicate delivery and nine process exits. The ignored
child test is explicitly invoked as a subprocess by the crash matrix.
[network.py](network.py) tests restart, dropped and malformed messages,
out-of-order and duplicate replies, two workers and failover.
[Examples.lean](Examples.lean) checks schedules and audits 12 results.
[check.py](check.py) compares six extractions including renumbered LLBC,
rejects 16 invalid handlers or effectful cores and rebuilds the proof
against fresh outputs. Five changes to pure Rust must break the proofs.

For extraction alone run

```sh
tmp=$(mktemp -d)
(cd examples/durable-pool && charon rustc --preset=aeneas --no-dedup-serialized-ast \
  --dest-file="$tmp/durable.llbc" -- --crate-type lib --edition 2021 durable.rs)
src/_build/default/main.exe -backend lean -distributed "$tmp/durable.llbc" -dest "$tmp"
cat "$tmp/DurableProgram.lean" "$tmp/DurableCore.lean"
```
