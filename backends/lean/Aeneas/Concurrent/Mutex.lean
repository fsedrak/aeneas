module
public import Aeneas.Concurrent.Schedule
@[expose] public section
namespace Aeneas.Concurrent

/-- One exclusive resource split between the mutex and two worker contexts. -/
structure Mutex where
  available : Bool := true
  left : Bool := false
  right : Bool := false

namespace Mutex

def owns (m : Mutex) (id : Bool) := if id then m.right else m.left

def separated (m : Mutex) : Bool :=
  m.available.toNat + m.left.toNat + m.right.toNat == 1

def transfer (m : Mutex) (id held : Bool) : Mutex :=
  if id then { m with available := !held, right := held }
  else { m with available := !held, left := held }

theorem exclusive (m : Mutex) (h : m.separated = true) :
    ¬ (m.owns false = true ∧ m.owns true = true) := by
  obtain ⟨a, l, r⟩ := m
  revert h
  cases a <;> cases l <;> cases r <;> decide

theorem acquire (m : Mutex) (id : Bool) (h : m.separated = true)
    (free : m.available = true) :
    (m.transfer id true).separated = true ∧ (m.transfer id true).owns id = true ∧
    (m.transfer id true).owns (!id) = m.owns (!id) := by
  obtain ⟨a, l, r⟩ := m
  revert h free
  cases a <;> cases l <;> cases r <;> cases id <;> decide

theorem release (m : Mutex) (id : Bool) (h : m.separated = true)
    (mine : m.owns id = true) :
    (m.transfer id false).separated = true ∧ (m.transfer id false).available = true ∧
    (m.transfer id false).owns (!id) = m.owns (!id) := by
  obtain ⟨a, l, r⟩ := m
  revert h mine
  cases a <;> cases l <;> cases r <;> cases id <;> decide

end Mutex
end Aeneas.Concurrent
