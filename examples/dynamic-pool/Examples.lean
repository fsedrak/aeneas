import Aeneas.Concurrent.BatchEndToEnd
open Aeneas.Std Aeneas.Concurrent.Batch extracted_batch

-- No handles. Admission still splits off the overflow.
example : observe 0 1 [1#u32,2#u32] 9#u32 false [] =
    ([2#u32], [], [1#u32]) := by rfl

example : observe 2 0 [3#u32] 9#u32 false [1,0] =
    ([3#u32], [(none,none),(none,none)], []) := by rfl

-- Worker 2 gets the cancelled ticket, worker 0 gets 8, worker 1 finds no work.
example : observe 3 2 [7#u32,8#u32,9#u32] 7#u32 false [2,0,1] =
    ([9#u32], [(some 8#u32,none),(none,none),(none,some 7#u32)], []) := by rfl

-- Lost notifications do not erase cancellations or untouched jobs.
example : observe 3 8 [7#u32,7#u32,3#u32,4#u32] 7#u32 true [0,2,1] =
    ([], [(none,some 7#u32),(none,none),(none,some 7#u32)], [4#u32]) := by rfl

def backwards (n : Nat) : Schedule n :=
  ⟨(List.range n).reverse, List.range n, List.reverse_perm _, .refl _⟩

theorem reversed_order (n : Nat) (jobs : List U32) :
    execute program n 131072 jobs 0#u32 false (List.range n).reverse =
      .ok (observe n 131072 jobs 0#u32 false (List.range n).reverse) :=
  (per_schedule n 131072 jobs 0#u32 false (backwards n)).1

example (jobs : List U32) :
    execute program 10000 131072 jobs 0#u32 false (List.range 10000).reverse =
      .ok (observe 10000 131072 jobs 0#u32 false (List.range 10000).reverse) :=
  reversed_order 10000 jobs

example : ¬ wellFormed {source with barrier := .literal 2} := by
  simp [wellFormed, source]

example : ¬ ([0,0] : List Nat).Perm (List.range 2) := by
  intro h
  have := h.mem_iff.mpr (show 1 ∈ List.range 2 by decide)
  simp at this

#print axioms extracted_batch.verified
#print axioms extracted_batch.successful
#print axioms extracted_batch.per_schedule
#print axioms Aeneas.Concurrent.Batch.assigned
#print axioms Aeneas.Concurrent.Batch.terminal_reachable
#print axioms Aeneas.Concurrent.Batch.route_spec
#print axioms Aeneas.Concurrent.Batch.pop_index
