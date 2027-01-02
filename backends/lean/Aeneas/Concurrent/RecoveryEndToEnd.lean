module
public import Aeneas.Concurrent.RecoveryProof
@[expose] public section
open Aeneas.Std Aeneas.Concurrent Aeneas.Concurrent.Monitor Aeneas.Concurrent.Recovery
namespace extracted_recovery

theorem decoded : Recovery.decode program = some fifo := by rfl

variable {n k : Nat} {jobs : List Job} {s : State Job} {c : Job → Nat} {out : List Report}

def Run (n k : Nat) (jobs : List Job) (s : State Job) (c : Job → Nat) (out : List Report) :=
  0 < n ∧ 0 < k ∧ ∃ p, Recovery.decode program = some p ∧
    Trace p worker n k (admit key [] jobs) s c out

theorem run_iff :
    Run n k jobs s c out ↔ 0 < n ∧ 0 < k ∧ Trace fifo worker n k (first key jobs) s c out := by
  simp [Run,decoded,admission]

theorem safety (h : Run n k jobs s c out) :
    Pool.Reach k (project s.view.pool) ∧ s.view.pool.queued.length ≤ k ∧
    s.view.pool.active.length + s.sleep.readers ≤ n ∧ Valid worker c ∧
    out = s.view.pool.completed.map expected := by
  obtain ⟨r,valid,log⟩ := erase (run_iff.mp h).2.2
  have m := forward r
  rw [show worker.receipt = expected from funext receipt_spec] at log
  exact ⟨channel_projection m, Pool.bounded (channel m), (waiting r).2.2,valid,log⟩

theorem prefixes (hn : 0 < n) (hk : 0 < k) (v : View Job) :
    (∃ sleep c, Run n k jobs ⟨v,sleep⟩ c out) ↔
      Model n k (first key jobs) v ∧ out = v.pool.completed.map expected := by
  constructor
  · rintro ⟨sleep,c,h⟩
    exact ⟨forward (erase (run_iff.mp h).2.2).1,(safety h).2.2.2.2⟩
  · rintro ⟨m,rfl⟩
    have trace := Recovery.lift worker (backward m)
    rw [show worker.receipt = expected from funext receipt_spec] at trace
    exact ⟨{},_,run_iff.mpr ⟨hn,hk,trace⟩⟩

/-- Rust appends reports in publication order. The ghost log is newest-first. -/
def Reports (n k : Nat) (jobs : List Job) (results : List Report) :=
  ∃ s c log, Run n k jobs s c log ∧ s.view.joined = true ∧ results = log.reverse

def ids (results : List Report) := results.map (fun r => key r.1)

theorem verified (hn : 0 < n) (hk : 0 < k) (results : List Report) :
    Reports n k jobs results ↔
      ∃ v, Model n k (first key jobs) v ∧ v.joined = true ∧
        results = v.pool.completed.reverse.map expected ∧ Pool.Reach k (project v.pool) ∧
        (ids results).Nodup ∧ (ids results).Perm ((first key jobs).map key) := by
  constructor
  · rintro ⟨s,c,log,h,done,rfl⟩
    have m := forward (erase (run_iff.mp h).2.2).1
    have eq := (safety h).2.2.2.2
    rw [eq,← List.map_reverse]
    obtain ⟨perm,nodup⟩ := exactly_once m done
    refine ⟨_,m,done,rfl,channel_projection m,?_,?_⟩
    · rw [ids,List.map_map]; exact nodup
    · rw [ids,List.map_map]; exact perm
  · rintro ⟨v,m,done,rfl,_⟩
    obtain ⟨sleep,c,h⟩ := (prefixes hn hk v (out := v.pool.completed.map expected)).mpr ⟨m,rfl⟩
    exact ⟨⟨v,sleep⟩,c,_,h,done,List.map_reverse⟩

theorem all_ids (h : Reports n k jobs out) (id : U32) :
    id ∈ ids out ↔ id ∈ jobs.map key := by
  have copy := h
  obtain ⟨s,c,log,r,_,_⟩ := copy
  obtain ⟨hn,hk,_⟩ := run_iff.mp r
  obtain ⟨_,_,_,_,_,_,perm⟩ := (verified hn hk out).mp h
  exact perm.mem_iff.trans (covers key id jobs)

theorem successful (hn : 0 < n) (hk : 0 < k) (input : List Job) :
    ∃ out, Reports n k input out := by
  obtain ⟨t,h,done⟩ := completes hn hk (Runs.start (jobs := first key input))
  exact ⟨_,t,_,_,run_iff.mpr ⟨hn,hk,Recovery.lift worker h⟩,done,rfl⟩

/-- From any intermediate crash count the same job can publish once
    without a new send, including when the queue is full or closed. -/
theorem recover_active (h : Run n k jobs s c out) (j : Job) (pre post : List Job)
    (active : s.view.pool.active = pre ++ j :: post) :
    Run n k jobs ⟨s.view.finish j pre post,s.sleep⟩ (setAttempt c j 0) (expected j :: out) := by
  obtain ⟨hn,hk,t⟩ := run_iff.mp h
  rw [← receipt_spec j]
  exact run_iff.mpr ⟨hn,hk,Recovery.settle j pre post t active⟩

/-- Even a partial log has no duplicate IDs. A supervisor retry cannot
    turn an already-published ID into another active job. -/
theorem prefix_unique (h : Run n k jobs s c out) :
    ((s.view.pool.active.map key) ++ ids out).Nodup := by
  obtain ⟨taken,eq,perm⟩ := fifo_prefix (forward (erase (run_iff.mp h).2.2).1)
  have distinct := unique key jobs
  rw [eq,List.map_append,List.nodup_append] at distinct
  have ordered := (perm.map key).nodup_iff.mp distinct.1
  rw [List.map_append] at ordered
  rw [(safety h).2.2.2.2,ids,List.map_map]
  exact ordered

/-- The attempted child can panic again without changing the shared state.
    Only the supervisor's attempt counter advances. -/
theorem restart_active (h : Run n k jobs s c out) (j : Job)
    (active : j ∈ s.view.pool.active) (failed : c j < failures j)
    (remaining : c j < budget j) :
    Run n k jobs s (setAttempt c j (c j + 1)) out := by
  obtain ⟨hn,hk,t⟩ := run_iff.mp h
  refine run_iff.mpr ⟨hn,hk,.crash j t active ?_ remaining⟩
  change child j (c j) = none
  rw [child_spec j _ (Nat.le_of_lt remaining)]
  split <;> grind

theorem progress_from_crash (h : Run n k jobs s c out) (pending : s.view.joined = false) :
    ∃ t c' out', Run n k jobs t c' out' ∧ Fire fifo Eq n k s t ∧ rank t + 1 = rank s := by
  obtain ⟨hn,hk,r⟩ := run_iff.mp h
  obtain ⟨t,step⟩ := progress hn hk (erase r).1 pending
  have advance : ∃ c' out', Run n k jobs t c' out' := by
    by_cases eq : t.view.pool.completed = s.view.pool.completed
    · exact ⟨_,_,run_iff.mpr ⟨hn,hk,.move r step eq⟩⟩
    · cases step with
      | finish v sleep x y pre post split e =>
        subst y
        exact ⟨_,_,recover_active h x pre post split⟩
      | _ => exact False.elim (eq rfl)
  obtain ⟨c',out',next⟩ := advance
  exact ⟨t,c',out',next,step,decreases step⟩

/-- Compare the actual option tags in the Rust log with the two
    terminal lists of the existing Channel abstraction. -/
theorem partition (h : Run n k jobs s c out) :
    (out.filter (fun r => r.2.1.isSome)).map Prod.fst = (project s.view.pool).completed ∧
    (out.filter (fun r => r.2.1.isNone)).map Prod.fst = (project s.view.pool).abandoned := by
  rw [(safety h).2.2.2.2]
  unfold project
  generalize s.view.pool.completed = js
  induction js with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases e : succeeds x <;> simp [expected,e] at ih ⊢ <;> exact ih

/-- A fair projected schedule admits a joined report. One monitor finish
    represents at most budget + 1 child invocations, by retry_bounds. -/
theorem fair_completion (hn : 0 < n) (hk : 0 < k)
    (e : Execution n k (first key jobs)) (fair : Fair e) :
    ∃ i, (e.atTime i).view.joined = true ∧
      Reports n k jobs ((e.atTime i).view.pool.completed.reverse.map expected) := by
  obtain ⟨i,_,done⟩ := terminates hn hk e fair 0
  have r := reachable e i
  obtain ⟨sleep,c',h⟩ := (prefixes hn hk (e.atTime i).view
    (out := (e.atTime i).view.pool.completed.map expected) (jobs := jobs)).mpr ⟨forward r,rfl⟩
  exact ⟨i,done,⟨(e.atTime i).view,sleep⟩,c',_,h,done,List.map_reverse⟩

end extracted_recovery
