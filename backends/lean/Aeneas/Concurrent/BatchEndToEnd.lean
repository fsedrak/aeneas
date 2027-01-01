module
public import Aeneas.Concurrent.BatchSource
public section
open Aeneas.Std Aeneas.Concurrent.Batch
namespace extracted_batch

theorem linked : Linked source program :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

/-- All finite worker counts, capacities, acquisition orders and finishing
orders. No assumption that worker count equals admitted job count. -/
theorem verified (n k : Nat) (jobs : List U32) (cancel : U32) (lost : Bool) (r : Report) :
    Results program n k jobs cancel lost r ↔
      SourceResults source n k jobs cancel lost r ∧ ∃ t, Matches k n jobs lost r t :=
  end_to_end linked n k jobs cancel lost r

theorem successful (n k : Nat) (jobs : List U32) (cancel : U32) (lost : Bool) :
    ∃ r, Results program n k jobs cancel lost r := feasible linked n k jobs cancel lost

theorem per_schedule (n k : Nat) (jobs : List U32) (cancel : U32) (lost : Bool)
    (s : Schedule n) :
    execute program n k jobs cancel lost s.acquire = .ok (observe n k jobs cancel lost s.acquire) ∧
    Matches k n jobs lost (observe n k jobs cancel lost s.acquire)
      (terminal s k jobs (cancels cancel)) :=
  ⟨simulate linked n k jobs cancel lost s, matches_model s k jobs cancel lost⟩

end extracted_batch
