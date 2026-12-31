module
public import Aeneas.Concurrent.PoolCorrespondence
public import Aeneas.Concurrent.PoolSource
public section
open Aeneas.Concurrent Aeneas.Concurrent.Orchestration Aeneas.Concurrent.PoolLayout
namespace extracted_pool

/-- The independently imported effects must agree with every field of the
native output. The parameters are inferred from source registers. -/
theorem linked : checked source = some program := by
  exact exact_layout ⟨41,42,43,44,41,false,55,77,true⟩

/-- All successful observable reports of the imported worker pool and
only those reports refine both existing queue histories. -/
theorem end_to_end (s : Schedule) (fault : Option Failure) (r : Report) :
    SourceReturns source s fault r ↔ fault = none ∧ Model s r :=
  (simulation linked s fault r).trans (correspondence s fault r)

theorem reports (r : Report) : (∃ s, SourceReturns source s none r) ↔
    r = expected true ∨ r = expected false := by
  simp only [simulation linked]
  exact outcomes _

theorem witnesses : SourceReturns source earlyLeft none (expected true) ∧
    SourceReturns source earlyRight none (expected false) :=
  ⟨(simulation linked ..).mpr left_witness, (simulation linked ..).mpr right_witness⟩

theorem no_success_after_failure (s : Schedule) (f : Failure) (r : Report) :
    ¬ SourceReturns source s (some f) r := by simp [end_to_end]

/-- Every joined delivery has a unique accepted ticket. The disconnected
worker owns a different queue and cannot contribute to these replies. -/
theorem joined_identity {s fault r} (h : SourceReturns source s fault r) :
    (r.replies.filterMap Prod.fst).Nodup ∧
    ∀ x ∈ r.replies.filterMap Prod.fst, x ∈ finalState.accepted := by
  obtain ⟨_,_,_,reach,_,delivered,_⟩ := (end_to_end ..).mp h
  rw [delivered]
  exact ⟨by decide, fun _ mem => Pool.no_invented_reply reach mem⟩

end extracted_pool
