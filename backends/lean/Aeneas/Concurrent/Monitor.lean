module
public import Aeneas.Concurrent.Channel
@[expose] public section
namespace Aeneas.Concurrent.Monitor

/-- Register-free operations. Loop sources and predicate closures are
    resolved by the typed LLBC reader. -/
inductive Op where
  | positiveWorkers | positiveCapacity | queue | vector | mutex | condvar
  | someOrBreak | share | loopStart | workers | clone | spawn | save | again | loopEnd
  | jobs | send | close | handles | join | unwrap | unique | report
  | lock | waitFull | waitEmptyOpen | enqueue | dequeue | broadcast
  | unlock | seal | receive | process | complete
  | distinct | recover
  deriving DecidableEq

structure Program where
  parent : List Op
  sender : List Op
  receiver : List Op
  shutdown : List Op
  consumer : List Op

inductive Guard where
  | full | emptyOpen
  deriving DecidableEq

def Guard.blocks (g : Guard) (k len : Nat) (closed : Bool) : Prop :=
  match g with
  | .full => len = k
  | .emptyOpen => len = 0 ∧ closed = false

structure Policy where
  write : Guard
  read : Guard
  onSend : Bool
  onTake : Bool
  onClose : Bool
  deriving DecidableEq

def decodeGuard : Op → Option Guard
  | .waitFull => some .full
  | .waitEmptyOpen => some .emptyOpen
  | _ => none

def release : List Op → Option Bool
  | [.broadcast,.unlock] => some true
  | [.unlock] => some false
  | _ => none

/-- Parse the control skeleton and retain the synchronization decisions.
    A missing broadcast changes the semantics, including on the close path. -/
def decode (p : Program) : Option Policy := do
  guard (p.parent = [.positiveWorkers,.positiveCapacity,.queue,.vector,.mutex,.condvar,
    .share,.vector,.loopStart,.workers,.someOrBreak,.clone,.spawn,.save,.again,.loopEnd,.loopStart,
    .jobs,.someOrBreak,.send,.again,.loopEnd,.close,.loopStart,.handles,.someOrBreak,.join,.unwrap,.again,.loopEnd,
    .unique,.unwrap,.report,.unwrap])
  guard (p.consumer = [.loopStart,.receive,.someOrBreak,.process,.lock,.unwrap,.complete,.unlock,.again,.loopEnd])
  let .lock :: .unwrap :: w :: .unwrap :: .enqueue :: ws := p.sender | none
  let .lock :: .unwrap :: r :: .unwrap :: .dequeue :: rs := p.receiver | none
  let .lock :: .unwrap :: .seal :: cs := p.shutdown | none
  return ⟨← decodeGuard w, ← decodeGuard r, ← release ws, ← release rs, ← release cs⟩

def fifo : Policy := ⟨.full,.emptyOpen,true,true,true⟩

variable {α : Type}

/-- The producer owns the unsent suffix. Accepted is ghost history.
    Active workers own one entry each. Joins are observed as one barrier. -/
structure View (α : Type) where
  todo : List α
  pool : Pool α := {}
  joined : Bool := false

structure Sleep where
  writer : Bool := false
  readers : Nat := 0
  deriving DecidableEq

def Sleep.notify (s : Sleep) (broadcast : Bool) : Sleep :=
  if broadcast then {} else s

structure State (α : Type) where
  view : View α
  sleep : Sleep := {}

def initial (jobs : List α) : State α := ⟨{todo := jobs},{}⟩

namespace View
def put (v : View α) (x : α) (xs : List α) : View α :=
  {v with todo := xs, pool := {v.pool with accepted := v.pool.accepted ++ [x], queued := v.pool.queued ++ [x]}}
def take (v : View α) (x : α) (xs : List α) : View α :=
  {v with pool := {v.pool with queued := xs, active := x :: v.pool.active}}
def finish (v : View α) (y : α) (pre post : List α) : View α :=
  {v with pool := {v.pool with active := pre ++ post, completed := y :: v.pool.completed}}
def shut (v : View α) : View α := {v with pool := {v.pool with closed := true}}
def join (v : View α) : View α := {v with joined := true}
end View

/-- Linearization points under the mutex. The worker computation between
    take and finish runs outside it. A waiter releases and later rechecks. -/
inductive Fire (p : Policy) (work : α → α → Prop) (n k : Nat) :
    State α → State α → Prop where
  | send (v : View α) (s : Sleep) (x xs) :
      v.todo = x :: xs → v.pool.closed = false → s.writer = false →
      ¬ p.write.blocks k v.pool.queued.length v.pool.closed →
      Fire p work n k ⟨v,s⟩ ⟨v.put x xs,s.notify p.onSend⟩
  | take (v : View α) (s : Sleep) (x xs) :
      v.pool.queued = x :: xs → v.pool.active.length + s.readers < n →
      ¬ p.read.blocks k v.pool.queued.length v.pool.closed →
      Fire p work n k ⟨v,s⟩ ⟨v.take x xs,s.notify p.onTake⟩
  | finish (v : View α) (s : Sleep) (x y pre post) :
      v.pool.active = pre ++ x :: post → work x y →
      Fire p work n k ⟨v,s⟩ ⟨v.finish y pre post,s⟩
  | close (v : View α) (s : Sleep) :
      v.todo = [] → v.pool.closed = false → s.writer = false →
      Fire p work n k ⟨v,s⟩ ⟨v.shut,s.notify p.onClose⟩
  | join (v : View α) (s : Sleep) :
      v.pool.closed = true → v.pool.queued = [] → v.pool.active = [] →
      s.readers = 0 → v.joined = false → ¬ p.read.blocks k 0 true →
      Fire p work n k ⟨v,s⟩ ⟨v.join,s⟩

inductive Pause (p : Policy) (n k : Nat) (v : View α) : Sleep → Sleep → Prop where
  | writer (s : Sleep) : v.todo ≠ [] → v.pool.closed = false →
      p.write.blocks k v.pool.queued.length v.pool.closed →
      Pause p n k v s {s with writer := true}
  | reader (s : Sleep) : v.pool.active.length + s.readers < n →
      p.read.blocks k v.pool.queued.length v.pool.closed →
      Pause p n k v s {s with readers := s.readers + 1}
  | wake (s t : Sleep) : t.readers ≤ s.readers → (t.writer = true → s.writer = true) →
      Pause p n k v s t

inductive Runs (p : Policy) (work : α → α → Prop) (n k : Nat) (jobs : List α) :
    State α → Prop where
  | start : Runs p work n k jobs (initial jobs)
  | fire {s t} : Runs p work n k jobs s → Fire p work n k s t → Runs p work n k jobs t
  | pause {v s t} : Runs p work n k jobs ⟨v,s⟩ → Pause p n k v s t → Runs p work n k jobs ⟨v,t⟩

end Aeneas.Concurrent.Monitor
