module
public import Aeneas.Concurrent.Direct
public section

open Aeneas Aeneas.Std Aeneas.Concurrent

namespace direct

/-- Each function comes from a different Rust closure. Aeneas checks the
arithmetic side conditions in both cases, including the overflow check. -/
theorem update (i : Bool) (x : U64) (bound : x.val < 2) :
    counter.worker i x ⦃ y => y.val = x.val + 1 ⦄ := by
  cases i <;> simp only [Joined.worker, counter, Bool.false_eq_true, ↓reduceIte,
    sections.left, sections.right] <;> step*

/-- The number of updates still owed exactly accounts for the distance to two. -/
theorem accounting {ts ps js o x} (r : counter.Reach ts ps js o x) :
    x.val + ps.length = 2 := by
  induction r with
  | init h =>
    change Result.ok 0#u64 = _ at h
    cases Result.ok_injective h
    rfl
  | spawn _ ih | acquire _ _ _ ih | join _ _ ih => exact ih
  | @release ts ps js x y i before wrote ih =>
    have mem := Joined.owner_pending before i rfl
    have pos := List.length_pos_of_mem mem
    have bound : x.val < 2 := by grind
    have h := update i x bound
    rw [wrote, WP.spec_ok] at h
    rw [List.length_erase_of_mem mem]
    grind

theorem guard_safe {ts ps js i x} (r : counter.Reach ts ps js (some i) x) :
    counter.worker i x ⦃ y => y.val = x.val + 1 ⦄ := by
  have count := accounting r
  have pos := List.length_pos_of_mem (Joined.owner_pending r i rfl)
  apply update
  grind

/-- Every normal execution reaching the parent's final read returns two. -/
theorem two_thread_counter (x : U64) (r : counter.Returns x) : x.val = 2 := by
  obtain ⟨ps, h⟩ := r
  have empty : ps = [] := by simpa using Joined.pending_join h
  simpa [empty] using accounting h

private theorem publishes (i : Bool) (x y : U64) (bound : x.val < 2)
    (next : y.val = x.val + 1) : counter.worker i x = .ok y := by
  have h := update i x bound
  generalize counter.worker i x = result at h ⊢
  cases result using Result.cases with
  | ret z =>
    rw [WP.spec_ok] at h
    exact congrArg Result.ok (UScalar.eq_of_val_eq (h.trans next.symm))
  | vis | div => simp at h

/-- Both lock acquisition orders can actually complete. -/
theorem either_order (i : Bool) :
    counter.Reach [] [!i] counter.joins none 1#u64 ∧ counter.Returns 2#u64 := by
  have start : counter.Reach [] [false, true] counter.joins none 0#u64 :=
    .spawn (.spawn (.init rfl))
  have once : counter.Reach [] [!i] counter.joins none 1#u64 := by
    cases i
    · exact .release (.acquire start (i := false) (by simp) (by simp))
        (publishes _ _ _ (by decide) rfl)
    · exact .release (.acquire start (i := true) (by simp) (by simp))
        (publishes _ _ _ (by decide) rfl)
  refine ⟨once, [], ?_⟩
  have both : counter.Reach [] [] counter.joins none 2#u64 := by
    cases i
    · exact .release (.acquire once (i := true) (by simp) (by simp))
        (publishes _ _ _ (by decide) rfl)
    · exact .release (.acquire once (i := false) (by simp) (by simp))
        (publishes _ _ _ (by decide) rfl)
  exact .join (.join both (by simp)) (by simp)

/-- No reachable prefix is stuck. The witnesses follow the same preconditions
as spawn, release, acquire, join and the final read, respectively. -/
theorem progress {ts ps js o x} (r : counter.Reach ts ps js o x) :
    ts ≠ [] ∨
    (∃ i y, o = some i ∧ counter.worker i x = .ok y) ∨
    (∃ i, o = none ∧ i ∉ ts ∧ i ∈ ps) ∨
    (∃ i rest, ts = [] ∧ js = i :: rest ∧ i ∉ ps) ∨
    (ts = [] ∧ js = [] ∧ o = none ∧ x.val = 2) := by
  by_cases todo : ts = []
  swap
  · exact .inl todo
  subst ts
  right
  cases o with
  | some i =>
    left
    have count := accounting r
    have pos := List.length_pos_of_mem (Joined.owner_pending r i rfl)
    have bound : x.val < 2 := by grind
    have small : x.val = 0 ∨ x.val = 1 := by grind
    rcases small with h | h
    · exact ⟨i, 1#u64, rfl, publishes _ _ _ bound (by rw [h]; rfl)⟩
    · exact ⟨i, 2#u64, rfl, publishes _ _ _ bound (by rw [h]; rfl)⟩
  | none =>
    right
    cases ps with
    | cons i rest => exact .inl ⟨i, rfl, by simp, by simp⟩
    | nil =>
      right
      cases js with
      | cons i rest => exact .inl ⟨i, rest, rfl, rfl, by simp⟩
      | nil => exact .inr ⟨rfl, rfl, rfl, two_thread_counter x ⟨[], r⟩⟩

end direct
