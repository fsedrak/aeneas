module
public import Std
@[expose] public section

namespace Aeneas.Concurrent

/-- A blocked actor makes no change. A fault is an invalid operation, never a wait. -/
inductive Outcome (σ : Type) where
  | blocked
  | fault
  | move (next : σ)

structure Machine (σ α : Type) where
  actors : List α
  step : σ → α → Outcome σ
  invariant : σ → Bool
  finished : σ → Bool

namespace Machine
variable {σ α : Type} (m : Machine σ α)

/-- Any finite interleaving, including arbitrary scheduler delays. -/
inductive Reach (start : σ) : σ → Prop where
  | init : Reach start start
  | delay {s} : Reach start s → Reach start s
  | advance {s t a} : Reach start s → a ∈ m.actors → m.step s a = .move t → Reach start t

def enabled (s : σ) : Bool :=
  m.actors.any fun a => match m.step s a with
    | .move _ => true
    | _ => false

/-- Fuel exhaustion with an enabled transition fails the certificate. -/
def check : Nat → σ → Bool
  | n, s =>
    (m.invariant s && (m.finished s || m.enabled s)) &&
    m.actors.all fun a => match m.step s a with
      | .blocked => true
      | .fault => false
      | .move t => match n with
        | 0 => false
        | k + 1 => check k t

theorem residual {start s : σ} {n : Nat} (h : m.check n start = true)
    (r : m.Reach start s) : ∃ k, m.check k s = true := by
  induction r with
  | init => exact ⟨n, h⟩
  | delay _ ih => exact ih
  | advance _ ha ht ih =>
    obtain ⟨k, hk⟩ := ih
    rw [check.eq_def, Bool.and_eq_true, List.all_eq_true] at hk
    have good := hk.2 _ ha
    rw [ht] at good
    cases k with
    | zero => contradiction
    | succ k => exact ⟨k, good⟩

theorem sound {start s : σ} {n : Nat} (h : m.check n start = true)
    (r : m.Reach start s) :
    m.invariant s = true ∧ (m.finished s = true ∨ m.enabled s = true) ∧
      ∀ a ∈ m.actors, m.step s a ≠ .fault := by
  obtain ⟨k, hk⟩ := m.residual h r
  rw [check.eq_def, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hk
  refine ⟨hk.1.1, hk.1.2, ?_⟩
  intro a ha bad
  have good := hk.2 a ha
  rw [bad] at good
  contradiction

/-- A certificate includes a path to completion, even from an intermediate state. -/
theorem completion {start s : σ} {n : Nat} (h : m.check n s = true)
    (r : m.Reach start s) : ∃ t, m.Reach start t ∧ m.finished t = true := by
  induction n generalizing s
  all_goals
    rw [check.eq_def, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
    rcases h.1.2 with done | enabled
    · exact ⟨s, r, done⟩
    unfold Machine.enabled at enabled
    obtain ⟨a, ha, hm⟩ := List.any_eq_true.mp enabled
    have next := h.2 a ha
    cases hs : m.step s a <;> rw [hs] at hm next <;> try contradiction
  rename_i k ih t
  exact ih (s := t) next (.advance r ha hs)

end Machine
end Aeneas.Concurrent
