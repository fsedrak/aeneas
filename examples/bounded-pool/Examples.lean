import Aeneas.Concurrent.PoolEndToEnd

open Aeneas.Concurrent Aeneas.Concurrent.Orchestration Aeneas.Concurrent.PoolLayout
open extracted_pool

-- A worker can take the first ticket even before the second spawn.
example : earlyLeft.legal ∧ earlyLeft.left.dequeue < earlyLeft.right.spawn := by decide
-- The right worker can finish second even when it took the first job.
example : earlyRight.legal ∧ earlyRight.right.dequeue < earlyRight.left.dequeue ∧
    earlyRight.left.finish < earlyRight.right.finish := by decide
example : (expected true).replies = [(none,some 41),(some 42,none)] := rfl
example : (expected false).replies = [(some 42,none),(none,some 41)] := rfl

-- Reject impossible schedules without timing assumptions or sleeps.
example : ¬ ({earlyLeft with right := {earlyLeft.right with acquire := 2}} : Schedule).legal :=
  by decide
example : ¬ ({earlyLeft with left := {earlyLeft.left with finish := 6}} : Schedule).legal :=
  by decide
example : ¬ ({earlyLeft with left := {earlyLeft.left with join := 11}} : Schedule).legal :=
  by decide
example : ¬ ({earlyLeft with probeLock := 13} : Schedule).legal := by decide
example : ¬ ({earlyLeft with cleanupJoin := 18} : Schedule).legal := by decide

-- Remove guard drop, swap the Arc fields, or erase join. None is certified.
example : checked {source with worker := source.worker.eraseIdx 6} = none := by decide +kernel
example : checked {source with parent := source.parent.set 22 (.captures 34 [29,27])} = none :=
  by decide +kernel
example : checked {source with mapper := source.mapper.tail} = none := by decide +kernel

example (s : Schedule) (r : Report) : ¬ SourceReturns source s (some .poisoned) r :=
  no_success_after_failure s _ r
example (s : Schedule) (r : Report) : ¬ SourceReturns source s (some .rightJoin) r :=
  no_success_after_failure s _ r
example (s : Schedule) (r : Report) : ¬ SourceReturns source s (some .cleanupJoin) r :=
  no_success_after_failure s _ r

#print axioms Aeneas.Concurrent.PoolLayout.simulation
#print axioms extracted_pool.end_to_end
#print axioms extracted_pool.reports
#print axioms extracted_pool.witnesses
#print axioms extracted_pool.no_success_after_failure
#print axioms extracted_pool.joined_identity
