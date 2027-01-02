module
public import Aeneas.Concurrent.RecoveryIR
public import Aeneas.Concurrent.Progress
@[expose] public section
open Aeneas.Concurrent.Monitor
namespace Aeneas.Concurrent.Recovery

variable {α β : Type} [DecidableEq α]

structure Worker (α β : Type) where
  budget : α → Nat
  child : α → Nat → Option β

abbrev Receipt (α β : Type) := α × Option β × Nat

def Worker.receipt (w : Worker α β) (x : α) : Receipt α β :=
  (x,retry w.child x 0 (w.budget x))

def setAttempt (c : α → Nat) (x : α) (i : Nat) : α → Nat :=
  fun y => if y = x then i else c y

/-- An attempt runs outside the mutex. On a failed join the supervisor
    retains the very same active ticket. Other workers may run at any time.
    The log is in reverse publication order like Channel.completed. -/
inductive Trace (p : Policy) (w : Worker α β) (n k : Nat) (jobs : List α) :
    State α → (α → Nat) → List (Receipt α β) → Prop where
  | start : Trace p w n k jobs (initial jobs) (fun _ => 0) []
  | move {s t c out} : Trace p w n k jobs s c out → Fire p Eq n k s t →
      t.view.pool.completed = s.view.pool.completed → Trace p w n k jobs t c out
  | pause {v s t c out} : Trace p w n k jobs ⟨v,s⟩ c out → Pause p n k v s t →
      Trace p w n k jobs ⟨v,t⟩ c out
  | crash {s c out} (x) : Trace p w n k jobs s c out → x ∈ s.view.pool.active →
      w.child x (c x) = none → c x < w.budget x →
      Trace p w n k jobs s (setAttempt c x (c x + 1)) out
  | publish {v s c out} (x pre post) : Trace p w n k jobs ⟨v,s⟩ c out →
      v.pool.active = pre ++ x :: post →
      (w.child x (c x) ≠ none ∨ c x = w.budget x) →
      Trace p w n k jobs ⟨v.finish x pre post,s⟩ (setAttempt c x 0)
        ((x,w.child x (c x),c x) :: out)

variable {p : Policy} {w : Worker α β} {n k : Nat} {jobs : List α}
  {s : State α} {c : α → Nat} {out : List (Receipt α β)}

def Valid (w : Worker α β) (c : α → Nat) :=
  ∀ x, c x ≤ w.budget x ∧
    retry w.child x (c x) (w.budget x - c x) = retry w.child x 0 (w.budget x) ∧
    ∀ i, i < c x → w.child x i = none

theorem restart (h : Valid w c) (x : α) (fail : w.child x (c x) = none)
    (left : c x < w.budget x) : Valid w (setAttempt c x (c x + 1)) := by
  intro y
  by_cases e : y = x
  · subst y
    simp only [setAttempt,ite_true]
    obtain ⟨_,same,prior⟩ := h x
    rw [show w.budget x - c x = w.budget x - (c x + 1) + 1 by grind,retry,fail] at same
    exact ⟨left,same,by grind⟩
  · simpa [setAttempt,e] using h y

omit [DecidableEq α] in
theorem terminal (h : Valid w c) (x : α)
    (stop : w.child x (c x) ≠ none ∨ c x = w.budget x) :
    (x,w.child x (c x),c x) = w.receipt x := by
  unfold Worker.receipt
  rw [← (h x).2.1]
  cases l : w.budget x - c x with
  | zero => rfl
  | succ left =>
    cases e : w.child x (c x) with
    | none => grind
    | some v => simp [retry,e]

theorem erase (h : Trace p w n k jobs s c out) :
    Runs p Eq n k jobs s ∧ Valid w c ∧ out = s.view.pool.completed.map w.receipt := by
  induction h with
  | start => exact ⟨.start,by simp [Valid],rfl⟩
  | move _ step same ih => exact ⟨.fire ih.1 step,ih.2.1,by rw [same,ih.2.2]⟩
  | pause _ step ih => exact ⟨.pause ih.1 step,ih.2⟩
  | crash x _ _ fail left ih => exact ⟨ih.1,restart ih.2.1 x fail left,ih.2.2⟩
  | publish x pre post _ split stop ih =>
    refine ⟨.fire ih.1 (.finish _ _ x x pre post split rfl),?_,?_⟩
    · intro y
      by_cases e : y = x
      · simp [setAttempt,e]
      · simpa [setAttempt,e] using ih.2.1 y
    · rw [terminal ih.2.1 x stop,ih.2.2]; rfl

/-- A bounded series of failed joins always reaches a publication.
    No queue slot or extra producer step is needed during recovery. -/
theorem settle {c : α → Nat} {v : View α} {sleep : Sleep} (x : α) (pre post : List α)
    (h : Trace p w n k jobs ⟨v,sleep⟩ c out)
    (split : v.pool.active = pre ++ x :: post) :
    Trace p w n k jobs ⟨v.finish x pre post,sleep⟩ (setAttempt c x 0)
      (w.receipt x :: out) := by
  by_cases stop : w.child x (c x) ≠ none ∨ c x = w.budget x
  · rw [← terminal (erase h).2.1 x stop]
    exact .publish x pre post h split stop
  · have bound := ((erase h).2.1 x).1
    have left : c x < w.budget x := by grind
    have failed : w.child x (c x) = none := by grind
    have next := Trace.crash x h (by simp [split]) failed left
    have same : setAttempt (setAttempt c x (c x+1)) x 0 = setAttempt c x 0 := by
      funext y
      by_cases e : y = x <;> simp [setAttempt,e]
    rw [← same]
    exact settle x pre post next split
termination_by w.budget x - c x
decreasing_by simp [setAttempt]; grind

theorem lift (w : Worker α β) (h : Runs p Eq n k jobs s) :
    Trace p w n k jobs s (fun _ => 0) (s.view.pool.completed.map w.receipt) := by
  induction h with
  | start => exact .start
  | pause _ step ih => exact .pause ih step
  | @fire s t _ step ih =>
    by_cases same : t.view.pool.completed = s.view.pool.completed
    · rw [same]
      exact .move ih step same
    · cases step with
      | finish v sleep x y pre post split e =>
        subst y
        have z : setAttempt (fun _ => 0) x 0 = (fun _ => 0) := by funext a; simp [setAttempt]
        have done := settle x pre post ih split
        rw [z] at done
        exact done
      | _ => exact False.elim (same rfl)

end Aeneas.Concurrent.Recovery
