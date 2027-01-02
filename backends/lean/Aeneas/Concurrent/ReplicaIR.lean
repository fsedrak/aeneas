module
public import Aeneas.Concurrent.ReplicaCore
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica

inductive Op where | read | decide | sync | reply
abbrev Answer := U64 × U64 × Bool

def answer (phase : Bool) (b h l : U64) : Answer :=
  if phase then if h < b then (b,l,true) else (h,l,false)
  else if b = h ∧ l < b then (h,b,true) else (h,l,false)

theorem advance_eq (p : Bool) (b h l : U64) :
    replica_core.advance p b h l = .ok (answer p b h l) := by
  cases p <;> simp [replica_core.advance, answer, gt_iff_lt] <;> split <;> rfl

inductive Frame where
  | start
  | loaded (high last : U64)
  | pending (a : Answer)
  | durable (a : Answer)
  | released (a : Answer)
  | invalid

/-- The storage contract makes sync atomic. An interrupted prefix never
releases a vote. A crash after sync retains the new terms without a reply. -/
def execute (p : Bool) (b h l : U64) : Frame → List Op → Result Frame
  | f, [] => .ok f
  | .start, .read :: ops => execute p b h l (.loaded h l) ops
  | .loaded x y, .decide :: ops => do
      let a ← replica_core.advance p b x y
      execute p b h l (.pending a) ops
  | .pending a, .sync :: ops => execute p b h l (.durable a) ops
  | .durable a, .reply :: ops => execute p b h l (.released a) ops
  | _, _ => .ok .invalid

def run (p : Bool) (b h l : U64) (ops : List Op) : Result (Option Answer) := do
  let f ← execute p b h l .start ops
  match f with
  | .released a => .ok (some a)
  | _ => .ok none

theorem ordered (p : Bool) (b h l : U64) :
    execute p b h l .start [.read,.decide,.sync] = .ok (.durable (answer p b h l)) ∧
    run p b h l [.read,.decide,.sync] = .ok none ∧
    run p b h l [.read,.decide,.sync,.reply] = .ok (some (answer p b h l)) := by
  simp [run,execute,advance_eq]

inductive Node where | a | b | c deriving DecidableEq
structure Rules where
  allow : Bool → U64 → U64 → U64 → Prop
  majority : (Node → Prop) → Prop
  better : U64 → U64 → Prop

def majority (f : Node → Prop) :=
  (f .a ∧ f .b) ∨ (f .b ∧ f .c) ∨ (f .a ∧ f .c)

def model : Rules where
  allow p b h l := if p then h < b else b = h ∧ l < b
  majority := majority
  better j k := k < j

open scoped Classical in
noncomputable def extracted (ops : List Op) : Rules where
  allow p b h l := run p b h l ops =
    .ok (some (if p then (b,l,true) else (h,b,true)))
  majority f := replica_core.quorum (decide (f .a)) (decide (f .b)) (decide (f .c)) = .ok true
  better j k := replica_core.prefer j k = .ok true

theorem rules_eq : extracted [.read,.decide,.sync,.reply] = model := by
  unfold extracted model
  congr 1
  · funext p b h l
    cases p <;> simp [ordered, answer]
  · funext f
    simp [replica_core.quorum, majority]
    grind
  · funext j k
    simp [replica_core.prefer, gt_iff_lt]

inductive Effect where
  | read_chunk | add_chunk | drain_stream | at_eof | release_frame
  | create_pending | write_pending | sync_pending | replace_vote | sync_parent | mark_durable
  | admitted | process_vote | send_reply | send_request | receive_reply | valid_header | read_payload
  | more_peers | ping | receive_result | current_result | commit_result
  | receive_tcp | dispatch | receive_udp | reply_udp | refresh | pulse | jobs
  | expired | elect | clients | more | prepare_peer | accept_peer | prepare_loop
  | accept_loop | promises | local_accept | accepted | install | serving | writing
  | read_round | submit_round | answer_client
  deriving DecidableEq

inductive Code where
  | stop | leave | again
  | act (op : Effect) (next : Code)
  | test (op : Effect) (yes no : Code)
  | repeatBody (body next : Code)

end Aeneas.Concurrent.Replica
