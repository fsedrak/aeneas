module
public import Aeneas.Concurrent.Channel
@[expose] public section
namespace Aeneas.Concurrent.Durable

inductive Op where
  | load | apply | persist | guardSend | transmit
  deriving DecidableEq

/-- Both crash cuts discard the volatile frame. The second cut has already
    committed a new record, even though it sent no packet. -/
inductive Cut where
  | before | after | normal
  deriving DecidableEq

variable {α : Type}

structure Frame (α : Type) where
  disk : α
  readBack : Option α := none
  decision : Option (α × Bool) := none
  emitted : Option α := none

def eval (f : α → α × Bool) (cut : Cut) : List Op → Frame α → Option (α × Option α)
  | [], s => some (s.disk,s.emitted)
  | .load :: ops, s => eval f cut ops {s with readBack := some s.disk}
  | .apply :: ops, s => do
    let before ← s.readBack
    eval f cut ops {s with decision := some (f before)}
  | .persist :: ops, s => do
    let (next,_) ← s.decision
    match cut with
    | .before => some (s.disk,s.emitted)
    | .after => some (next,s.emitted)
    | .normal => eval f cut ops {s with disk := next}
  | .guardSend :: ops, s => do
    let (_,send) ← s.decision
    if send then eval f cut ops s else some (s.disk,s.emitted)
  | .transmit :: ops, s => do
    let (next,_) ← s.decision
    eval f cut ops {s with emitted := some next}

def atomic (old : α) (next : α × Bool) : Cut → α × Option α
  | .before => (old,none)
  | .after => (next.1,none)
  | .normal => (next.1, if next.2 then some next.1 else none)

theorem ordered (f : α → α × Bool) (r : α) (cut : Cut) :
    eval f cut [.load,.apply,.persist,.guardSend,.transmit] {disk := r} =
      some (atomic r (f r) cut) := by
  cases cut <;> cases h : f r with
  | mk next send => cases send <;> simp [eval,atomic,h]

end Aeneas.Concurrent.Durable
