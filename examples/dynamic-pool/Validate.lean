import Aeneas.Concurrent.BatchSource
open Aeneas.Std Aeneas.Concurrent.Batch extracted_batch

theorem certify : Linked source program := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem check_all (n k : Nat) (jobs : List U32) (cancel : U32) (lost : Bool) (r : Report) :
    Results program n k jobs cancel lost r ↔
      SourceResults source n k jobs cancel lost r ∧
      ∃ t, Matches (source.cap.eval n k) (source.count.eval n k) jobs lost r t :=
  end_to_end certify n k jobs cancel lost r
