module
public import Std
@[expose] public section
namespace Aeneas.Concurrent

/-- Each accepted occurrence has a ticket. Workers may complete out of order.
Close stops producers and allows draining. Disconnect abandons the queued
tickets explicitly. Losing a reply never removes a completed ticket. -/
structure Pool (α : Type) where
  accepted : List α := []
  queued : List α := []
  active : List α := []
  completed : List α := []
  abandoned : List α := []
  closed : Bool := false

namespace Pool
variable {α : Type} {capacity : Nat}

inductive Step (capacity : Nat) : Pool α → Pool α → Prop where
  | send (s : Pool α) (x) : s.closed = false → s.queued.length < capacity →
      Step capacity s {s with accepted := s.accepted ++ [x], queued := s.queued ++ [x]}
  | take (s : Pool α) (x rest) : s.queued = x :: rest →
      Step capacity s {s with queued := rest, active := x :: s.active}
  | finish (s : Pool α) (x pre post) : s.active = pre ++ x :: post →
      Step capacity s {s with active := pre ++ post, completed := x :: s.completed}
  | cancel (s : Pool α) (x pre post) : s.active = pre ++ x :: post →
      Step capacity s {s with active := pre ++ post, abandoned := x :: s.abandoned}
  | close (s : Pool α) : Step capacity s {s with closed := true}
  | disconnect (s : Pool α) :
      Step capacity s {s with closed := true, queued := [], abandoned := s.queued ++ s.abandoned}
  | wait (s : Pool α) : Step capacity s s

inductive Reach (capacity : Nat) : Pool α → Prop where
  | init : Reach capacity {}
  | next {s t} : Reach capacity s → Step capacity s t → Reach capacity t

def tickets (s : Pool α) := s.queued ++ s.active ++ s.completed ++ s.abandoned

theorem conserved [DecidableEq α] {s : Pool α} (r : Reach capacity s) (x : α) :
    s.accepted.count x = s.tickets.count x := by
  induction r with
  | init => rfl
  | next _ step ih =>
    simp only [tickets, List.count_append] at ih
    cases step <;> simp_all only [tickets, List.count_append, List.count_cons,
      List.count_nil] <;> grind

theorem bounded {s : Pool α} (r : Reach capacity s) : s.queued.length ≤ capacity := by
  induction r with
  | init => exact Nat.zero_le _
  | next _ step ih => cases step <;> simp_all <;> grind

theorem no_invented_reply [DecidableEq α] {s : Pool α} (r : Reach capacity s)
    {x : α} (done : x ∈ s.completed) : x ∈ s.accepted := by
  rw [← List.count_pos_iff, conserved r]
  apply List.count_pos_iff.mpr
  simp [tickets, done]

theorem closed_stays_closed {s t : Pool α} (step : Step capacity s t) (h : s.closed = true) :
    t.closed = true := by cases step <;> simp_all

end Pool
end Aeneas.Concurrent
