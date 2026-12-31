import Aeneas.Concurrent.Direct
open Aeneas Aeneas.Std Aeneas.Concurrent direct

theorem increments : counter.Adds 1 := by
  intro f mem x h
  simp only [counter, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;>
    simp only [sections.left, sections.right, sections.worker2] <;> step*

theorem three {z : U64} (r : counter.Returns z) : z.val = 3 :=
  Many.counter increments (x := 0#u64) rfl r (by decide)
