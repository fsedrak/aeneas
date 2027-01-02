import Aeneas.Concurrent.RecoveryEndToEnd
open Aeneas.Std Aeneas.Concurrent Aeneas.Concurrent.Monitor Aeneas.Concurrent.Recovery
open extracted_recovery

def transient : Job := (7#u32,42#u32,2#u32,2#u32)
def permanent : Job := (8#u32,42#u32,3#u32,2#u32)
def conflict : Job := (7#u32,99#u32,0#u32,0#u32)

example : first key [transient,permanent,conflict] = [transient,permanent] := by decide +kernel
example : worker.receipt transient = (transient,some 42#u32,2) := by rw [receipt_spec]; rfl
example : worker.receipt permanent = (permanent,none,2) := by rw [receipt_spec]; rfl

example : ¬ Reports 1 1 [transient,conflict] [expected transient,expected conflict] := by
  intro h
  obtain ⟨_,_,_,_,_,uniqueIds,_⟩ := (verified (by decide) (by decide) _).mp h
  simp [ids,expected,key,transient,conflict] at uniqueIds

example (s : State Job) (c : Job → Nat) : ¬ Run 0 1 [] s c [] := by simp [Run]
example : Recovery.decode {program with attempts := [.spawn,.join]} = none := by rfl
example : Recovery.decode {program with admission := []} = none := by rfl

-- Capacity one, two supervisors. Job 1 crashes while job 2 is queued.
-- Job 2 then commits before job 1 retries. Neither needs a new send.
def demo : Worker Nat Nat := ⟨fun _ => 1, fun x i => if x = 1 ∧ i = 0 then none else some x⟩

example :
    ∃ s c, Trace fifo demo 2 1 [1,2] s c [(1,some 1,1),(2,some 2,0)] ∧
      s.view.joined = true := by
  let a : View Nat := {todo := [1,2]}
  let b := a.put 1 [2]
  let d := b.take 1 []
  let e := d.put 2 []
  let f := e.shut.take 2 []
  let g := f.finish 2 [] [1]
  let h := g.finish 1 [] []
  let z : Nat → Nat := fun _ => 0
  let crashed := setAttempt z 1 1
  have init : Trace fifo demo 2 1 [1,2] ⟨a,{}⟩ z [] := .start
  have one : Trace fifo demo 2 1 [1,2] ⟨b,{}⟩ z [] :=
    .move init (.send _ _ 1 [2] rfl rfl rfl (by simp [fifo,Guard.blocks,a])) rfl
  have busy : Trace fifo demo 2 1 [1,2] ⟨d,{}⟩ z [] :=
    .move one (.take _ _ 1 [] rfl (by decide) (by simp [fifo,Guard.blocks,b,View.put,a])) rfl
  have full : Trace fifo demo 2 1 [1,2] ⟨e,{}⟩ z [] :=
    .move busy (.send _ _ 2 [] rfl rfl rfl (by simp [fifo,Guard.blocks,d,View.take])) rfl
  have failed : Trace fifo demo 2 1 [1,2] ⟨e,{}⟩ crashed [] :=
    .crash 1 full (by decide) rfl (by decide)
  have closed : Trace fifo demo 2 1 [1,2] ⟨e.shut,{}⟩ crashed [] :=
    .move failed (.close _ _ rfl rfl rfl) rfl
  have both : Trace fifo demo 2 1 [1,2] ⟨f,{}⟩ crashed [] :=
    .move closed (.take _ _ 2 [] rfl (by decide) (by simp [fifo,Guard.blocks,View.shut])) rfl
  have second : Trace fifo demo 2 1 [1,2] ⟨g,{}⟩ (setAttempt crashed 2 0) [(2,some 2,0)] :=
    .publish 2 [] [1] both rfl (.inl (by decide))
  have last : Trace fifo demo 2 1 [1,2] ⟨h,{}⟩ _ [(1,some 1,1),(2,some 2,0)] :=
    .publish 1 [] [] second rfl (.inr rfl)
  exact ⟨⟨h.join,{}⟩,_,.move last (.join _ _ rfl rfl rfl rfl rfl (by simp [fifo,Guard.blocks])) rfl,rfl⟩

#print axioms extracted_recovery.verified
#print axioms extracted_recovery.prefixes
#print axioms extracted_recovery.all_ids
#print axioms extracted_recovery.safety
#print axioms extracted_recovery.successful
#print axioms extracted_recovery.prefix_unique
#print axioms extracted_recovery.restart_active
#print axioms extracted_recovery.recover_active
#print axioms extracted_recovery.progress_from_crash
#print axioms Aeneas.Concurrent.Recovery.receipt_spec
#print axioms Aeneas.Concurrent.Recovery.channel_projection
#print axioms Aeneas.Concurrent.Recovery.admission
#print axioms Aeneas.Concurrent.Recovery.retry_bounds
#print axioms Aeneas.Concurrent.Recovery.attempts_iff
#print axioms extracted_recovery.partition
#print axioms extracted_recovery.fair_completion
