module
public import Aeneas.Concurrent.StreamProgram
public import Aeneas.Concurrent.StreamProcess
public import Aeneas.Concurrent.Progress
@[expose] public section
open Aeneas.Std Aeneas.Concurrent Aeneas.Concurrent.Monitor
namespace extracted_stream

def work (x y : U32) := stream_process.process x = .ok y

theorem processing : work = @Eq U32 := by
  funext x y
  simp [work,stream_process.process]

theorem decoded : decode program = some fifo := by rfl

variable {n k : Nat} {jobs : List U32} {s : State U32}

def Run (n k : Nat) (jobs : List U32) (s : State U32) :=
  0 < n ∧ 0 < k ∧ ∃ p, decode program = some p ∧ Runs p work n k jobs s

theorem run_iff : Run n k jobs s ↔ 0 < n ∧ 0 < k ∧ Runs fifo Eq n k jobs s := by
  simp [Run,decoded,processing]

theorem prefixes (hn : 0 < n) (hk : 0 < k) (v : View U32) :
    (∃ w, Run n k jobs ⟨v,w⟩) ↔ Model n k jobs v := by
  constructor
  · rintro ⟨_,h⟩
    exact forward (run_iff.mp h).2.2
  · intro h
    exact ⟨{},run_iff.mpr ⟨hn,hk,backward h⟩⟩

-- Use the same decidable equality as Pool.conserved for occurrence counts.
local instance : BEq U32 := instBEqOfDecidableEq

def Reports (n k : Nat) (jobs out : List U32) :=
  ∃ s, Run n k jobs s ∧ s.view.joined = true ∧ out = s.view.pool.completed.reverse

theorem verified (hn : 0 < n) (hk : 0 < k) (out : List U32) :
    Reports n k jobs out ↔
    ∃ v, Model n k jobs v ∧ v.joined = true ∧ out = v.pool.completed.reverse ∧
      Pool.Reach k v.pool ∧ ∀ x, out.count x = jobs.count x := by
  constructor
  · rintro ⟨s,h,done,rfl⟩
    have m := forward (run_iff.mp h).2.2
    exact ⟨_,m,done,rfl,channel m,exact_report m done⟩
  · rintro ⟨v,m,done,rfl,_⟩
    obtain ⟨w,h⟩ := (prefixes hn hk v).mpr m
    exact ⟨⟨v,w⟩,h,done,rfl⟩

theorem safety (h : Run n k jobs s) (x : U32) :
    Pool.Reach k s.view.pool ∧ s.view.pool.queued.length ≤ k ∧
    jobs.count x = s.view.todo.count x + s.view.pool.queued.count x +
      s.view.pool.active.count x + s.view.pool.completed.count x := by
  have m := forward (run_iff.mp h).2.2
  exact ⟨channel m,accounting m x⟩

theorem fifo_order (h : Run n k jobs s) :
    s.view.pool.active.length + s.sleep.readers ≤ n ∧
    ∃ taken, jobs = taken ++ (s.view.pool.queued ++ s.view.todo) ∧
      taken.Perm (s.view.pool.active ++ s.view.pool.completed) := by
  have r := (run_iff.mp h).2.2
  exact ⟨(waiting r).2.2,fifo_prefix (forward r)⟩

theorem after_close (h : Run n k jobs s) (closed : s.view.pool.closed = true)
    {p t} (step : Fire p work n k s t) :
    s.view.todo = [] ∧ t.view.pool.accepted = s.view.pool.accepted ∧
      t.view.pool.closed = true := by
  have done := (history (forward (run_iff.mp h).2.2)).2.2.1 closed
  cases step <;> simp_all [View.take,View.finish,View.join]

theorem deadlock_free (h : Run n k jobs s) (pending : s.view.joined = false) :
    ∃ p t, decode program = some p ∧ Fire p work n k s t ∧ Run n k jobs t := by
  obtain ⟨hn,hk,r⟩ := run_iff.mp h
  obtain ⟨t,f⟩ := progress hn hk r pending
  rw [processing]
  exact ⟨_,t,decoded,f,run_iff.mpr ⟨hn,hk,.fire r f⟩⟩

theorem successful (hn : 0 < n) (hk : 0 < k) (input : List U32) :
    ∃ out, Reports n k input out := by
  obtain ⟨t,r,d⟩ := completes hn hk (Runs.start (jobs := input))
  exact ⟨_,t,run_iff.mpr ⟨hn,hk,r⟩,d,rfl⟩

theorem fair_completion (hn : 0 < n) (hk : 0 < k)
    (e : Execution n k jobs) (fair : Fair e) :
    ∃ i, (e.atTime i).view.joined = true ∧
      Reports n k jobs (e.atTime i).view.pool.completed.reverse := by
  obtain ⟨i,_,done⟩ := terminates hn hk e fair 0
  exact ⟨i,done,_,run_iff.mpr ⟨hn,hk,reachable e i⟩,done,rfl⟩

end extracted_stream
