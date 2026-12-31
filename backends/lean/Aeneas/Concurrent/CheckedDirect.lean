module
public import Aeneas.Concurrent.Source
public import Aeneas.Concurrent.DirectProof
public import Aeneas.Concurrent.Places
public import Aeneas.Concurrent.Witness
public section

open Aeneas Aeneas.Std Aeneas.Concurrent.Validation

namespace direct

open Aeneas.Concurrent.Layout

theorem validated : validate raw witness = true := by decide +kernel
theorem imported : decode raw = source := by rfl
theorem checked : check source witness = true := imported ▸ sound validated

theorem from_places {ps x} (run : Prefix (decode raw) [] ps [] none x) : x.val = 2 :=
  two_thread_counter x ⟨ps, forward validated linked run⟩

theorem trace {ops es e} (mem : ops ∈ [raw.parent,raw.first,raw.second])
    (run : SourceTrace ops es e) :
    ∃ code ∈ plan witness raw.firstKey raw.secondKey, TargetTrace code es e :=
  covered validated mem run

-- Keep the proven target unchanged while tampering with source operands or edges.
example : validate {raw with parent := parentCode.set 5 (.capture 7 8 10)} witness = false :=
  by decide +kernel
example : validate {raw with first := firstCode.eraseIdx 8} witness = false := by decide +kernel
example : validate {raw with parent := parentCode.eraseIdx 13} witness = false := by decide +kernel
example : validate {raw with second := secondCode.set 9 .panic} witness = false := by decide +kernel
example : validate {raw with first := firstCode.set 10 (.drop 1 [3])} witness = false :=
  by decide +kernel
example : validate {raw with first := firstCode.set 6 (.call .mutable 8 9 [1])} witness = false :=
  by decide +kernel
example : validate {raw with parent := parentCode.set 0 (.init 2 2#u64 [])} witness = false :=
  by decide +kernel

theorem checked_counter {ps x} (run : Prefix source [] ps [] none x) : x.val = 2 :=
  two_thread_counter x ⟨ps, simulation checked linked run⟩

example : check {source with left := [.lock 0, .read, .add 1#u64, .release]} witness = false :=
  by decide +kernel
example : check {source with right := .unknown :: source.right} witness = false := by decide +kernel
example : check {source with left := .lock 1 :: source.left.tail} witness = false := by decide +kernel
example : check {source with joins := [false]} witness = false := by decide +kernel
example : check source {witness with initial := 2#u64} = false := by decide +kernel

example : check {source with left := [.lock 0, .read, .add 1#u64, .release, .store]} witness =
    false := by decide +kernel

/-- The source relation admits a complete execution. -/
theorem completed : Prefix source [] [] [] none 2#u64 := by
  have start : Prefix source [] [false,true] [false,true] none 0#u64 :=
    .spawn (.spawn .init)
  have add (x y : U64) (lt : x.val < 2) (eq : y.val = x.val + 1) :
      x + 1#u64 = Result.ok y := by
    have h := update false x lt
    change x + 1#u64 ⦃ z => z.val = x.val + 1 ⦄ at h
    generalize x + 1#u64 = result at h ⊢
    cases result using Result.cases with
    | ret z =>
      rw [WP.spec_ok] at h
      exact congrArg Result.ok (UScalar.eq_of_val_eq (h.trans eq.symm))
    | vis | div => simp at h
  have one : Prefix source [] [true] [false,true] none 1#u64 := by
    refine .release (.acquire start (i := false) (by simp) (by simp)) ?_
    rw [← add 0#u64 1#u64 (by decide) rfl]
    exact .guarded _ _
  have both : Prefix source [] [] [false,true] none 2#u64 := by
    refine .release (.acquire one (i := true) (by simp) (by simp)) ?_
    rw [← add 1#u64 2#u64 (by decide) rfl]
    exact .guarded _ _
  exact .join (.join both (by simp)) (by simp)

theorem raw_completed : Prefix (decode raw) [] [] [] none 2#u64 := by
  rw [imported]
  exact completed

end direct
