module
public import Aeneas.Concurrent.PoolProof
@[expose] public section
open Aeneas.Std core_queue
namespace Aeneas.Concurrent.Orchestration

inductive Action where
  | send (ticket : Nat)
  | shareMutex | shareBarrier | spawn (handle : Nat) | disconnect
  | close
  | lock
  | take
  | unlock
  | wait
  | finish (cancelIf : Nat)
  | deliver (lost : Bool)
  | join (handle : Nat)
  | probe
  deriving DecidableEq

structure Program where
  producer : List Action
  workers : Nat
  parties : Nat
  launch : List Action
  cleanup : List Action
  receiver : List Action
  collect : List Action
  disconnectJob : Nat
  finalJob : Nat
  dropLast : Bool

abbrev Reply := Option Nat × Option Nat

/-- Rust Report, with the Vec in handle order and the disconnected queue
observed through its FIFO contents. -/
structure Report where
  admissions : List (Option Nat)
  replies : List Reply
  drained : Option Nat
  overflow : Option Nat
  abandoned : List Nat
  lost : Reply
  deriving DecidableEq, Repr

/-- Logical times are unbounded. Unrelated events can occur in either order.
A join timestamp denotes successful return, not the beginning of the wait. -/
structure Thread where
  spawn : Nat
  acquire : Nat
  dequeue : Nat
  release : Nat
  arrive : Nat
  finish : Nat
  join : Nat
  deriving Repr

structure Schedule where
  left : Thread
  right : Thread
  probeLock : Nat
  probe : Nat
  probeRelease : Nat
  cleanupSpawn : Nat
  disconnect : Nat
  cleanupJoin : Nat
  deriving Repr

def Thread.ordered (w : Thread) :=
  w.spawn < w.acquire ∧ w.acquire < w.dequeue ∧ w.dequeue < w.release ∧
  w.release < w.arrive ∧ w.arrive < w.finish ∧ w.finish < w.join

def Schedule.legal (s : Schedule) :=
  s.left.ordered ∧ s.right.ordered ∧ s.left.spawn < s.right.spawn ∧
  s.right.spawn < s.left.join ∧ s.left.join < s.right.join ∧
  (s.left.release < s.right.acquire ∨ s.right.release < s.left.acquire) ∧
  s.left.arrive < s.right.finish ∧ s.right.arrive < s.left.finish ∧
  s.right.join < s.probeLock ∧ s.probeLock < s.probe ∧ s.probe < s.probeRelease ∧
  s.probeRelease < s.cleanupSpawn ∧ s.cleanupSpawn < s.disconnect ∧ s.disconnect < s.cleanupJoin

instance (w : Thread) : Decidable w.ordered := by unfold Thread.ordered; infer_instance
instance (s : Schedule) : Decidable s.legal := by unfold Schedule.legal; infer_instance

inductive Failure where
  | spawn | poisoned | worker | leftJoin | rightJoin | cleanupJoin
  deriving DecidableEq

/-- Only the two guarded removes contend. After the barrier each child
computes on its private, moved job. A Vec iterator consumes handles in
insertion order, independently of which child finished first. -/
def work (x cancel : Nat) (lost : Bool) : Result Reply := do
  let (out, abandoned) ← finish (some x) (x == cancel)
  let reply ← deliver out lost
  Result.ok (reply, abandoned)

structure Inputs where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  cancel : Nat
  lost : Bool

/-- Decode only complete fork/join groups with both Arc captures. -/
def decode (p : Program) : Option Inputs := do
  let [.send a, .send b, .send c, .close, .send d] := p.producer | none
  let 2 := p.workers | none
  let 2 := p.parties | none
  let [.shareMutex, .shareBarrier, .spawn 0, .spawn 1] := p.launch | none
  let [.lock, .take, .unlock, .wait, .finish cancel, .deliver lost] := p.receiver | none
  let [.join 0, .join 1, .lock, .probe, .unlock] := p.collect | none
  let [.spawn 2, .disconnect, .join 2] := p.cleanup | none
  some ⟨a,b,c,d,cancel,lost⟩

def unwrapJob : Option Nat → Result Nat
  | none => .fail .panic
  | some x => .ok x

def run (p : Program) (input : Inputs) (leftFirst : Bool) : Result Report := do
  let ⟨a,b,c,d,cancel,lost⟩ := input
  let (q, ra) ← send .Empty false a
  let (q, rb) ← send q false b
  let (q, rc) ← send q false c
  let (q, rd) ← send q true d
  let (q, one) ← take q none
  let first ← unwrapJob one
  let (q, two) ← take q none
  let second ← unwrapJob two
  let (l, r) := if leftFirst then (first, second) else (second, first)
  let left ← work l cancel lost
  let right ← work r cancel lost
  let (_, drained) ← take q none
  let (other, overflow) ← send .Empty false p.disconnectJob
  let (_, abandoned) ← disconnect other
  let (out, discarded) ← finish (some p.finalJob) false
  let delivered ← deliver out p.dropLast
  Result.ok ⟨[ra,rb,rc,rd], [left,right], drained, overflow,
    QueueProof.contents abandoned, (delivered,discarded)⟩

def execute (p : Program) (leftFirst : Bool) : Result Report :=
  match decode p with
  | none => .fail .panic
  | some input => run p input leftFirst

/-- Illegal schedules cannot represent returning executions. An actual
unwrap failure unwinds and produces no successful Report. -/
def Returns (p : Program) (s : Schedule) (fault : Option Failure) (r : Report) :=
  s.legal ∧ fault = none ∧ execute p (decide (s.left.acquire < s.right.acquire)) = .ok r

theorem fail_closed {p s f r} : ¬ Returns p s (some f) r := by simp [Returns]

theorem serialization {s : Schedule} (h : s.legal) :
    (s.left.acquire < s.right.acquire ↔ s.left.dequeue < s.right.dequeue) ∧
    (s.left.dequeue < s.right.dequeue ↔ s.left.release < s.right.acquire) ∧
    (s.right.dequeue < s.left.dequeue ↔ s.right.release < s.left.acquire) := by
  unfold Schedule.legal Thread.ordered at h
  grind

end Aeneas.Concurrent.Orchestration
