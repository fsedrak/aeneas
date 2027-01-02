module
public import Aeneas.Concurrent.MonitorProof
@[expose] public section
namespace Aeneas.Concurrent.Monitor
variable {α : Type} {n k : Nat} {jobs : List α} {s t : State α}

def Enabled (n k : Nat) (s : State α) := ∃ t, Fire fifo Eq n k s t

theorem progress (workers : 0 < n) (capacity : 0 < k)
    (h : Runs fifo Eq n k jobs s) (pending : s.view.joined = false) : Enabled n k s := by
  obtain ⟨v,w⟩ := s
  obtain ⟨writer,reader,_⟩ := waiting h
  have closed := (history (forward h)).2.2.1
  simp only at writer reader closed pending
  cases a : v.pool.active with
  | cons x xs => exact ⟨_, .finish v w x x [] xs a rfl⟩
  | nil =>
    cases q : v.pool.queued with
    | cons x xs =>
      have awake : w.readers = 0 := by grind
      exact ⟨_, .take v w x xs q (by simp [a,awake,workers]) (by simp [fifo,Guard.blocks,q])⟩
    | nil =>
      have ready : w.writer = false := by simp [q] at writer; grind
      cases c : v.pool.closed with
      | true =>
        have awake : w.readers = 0 := by grind
        exact ⟨_, .join v w c q a awake pending (by simp [fifo,Guard.blocks])⟩
      | false =>
        cases d : v.todo with
        | nil => exact ⟨_, .close v w d c ready⟩
        | cons x xs => exact ⟨_, .send v w x xs d c ready (by simp [fifo,Guard.blocks,q]; grind)⟩

/-- Unsent jobs require three actions, queued jobs two, active jobs one.
    Closing and the join barrier have one remaining action each. -/
def rank (s : State α) : Nat :=
  3 * s.view.todo.length + 2 * s.view.pool.queued.length + s.view.pool.active.length +
    (if s.view.pool.closed then 0 else 1) + (if s.view.joined then 0 else 1)

theorem decreases (step : Fire fifo Eq n k s t) : rank t + 1 = rank s := by
  cases step <;> simp_all [rank,View.put,View.take,View.finish,View.shut,View.join] <;> grind

theorem completes {s : State α} (workers : 0 < n) (capacity : 0 < k)
    (h : Runs fifo Eq n k jobs s) :
    ∃ t, Runs fifo Eq n k jobs t ∧ t.view.joined = true := by
  cases e : s.view.joined with
  | true => exact ⟨s,h,e⟩
  | false =>
    obtain ⟨t,step⟩ := progress workers capacity h e
    have := decreases step
    exact completes (s := t) workers capacity (.fire h step)
termination_by rank s
decreasing_by grind

/-- A scheduler may stutter, park and spuriously resume any number of
    times. If useful work is enabled, it must eventually schedule some. -/
structure Execution (n k : Nat) (jobs : List α) where
  atTime : Nat → State α
  start : atTime 0 = initial jobs
  step : ∀ i, Fire fifo Eq n k (atTime i) (atTime (i+1)) ∨
    ((atTime (i+1)).view = (atTime i).view ∧
      Pause fifo n k (atTime i).view (atTime i).sleep (atTime (i+1)).sleep)

def Fair (e : Execution n k jobs) :=
  ∀ i, Enabled n k (e.atTime i) →
    ∃ j, i ≤ j ∧ Fire fifo Eq n k (e.atTime j) (e.atTime (j+1))

theorem reachable (e : Execution n k jobs) (i : Nat) : Runs fifo Eq n k jobs (e.atTime i) := by
  induction i with
  | zero => rw [e.start]; exact .start
  | succ i ih =>
    rcases e.step i with h | ⟨eq,p⟩
    · exact .fire ih h
    · have a := Runs.pause ih p
      rw [← eq] at a
      exact a

theorem nonincreasing (e : Execution n k jobs) {i j : Nat} (h : i ≤ j) :
    rank (e.atTime j) ≤ rank (e.atTime i) := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans _ ih
    rcases e.step j with h | ⟨eq,_⟩
    · have := decreases h
      grind
    · simp [rank,eq]

theorem terminates (workers : 0 < n) (capacity : 0 < k) (e : Execution n k jobs) (fair : Fair e)
    (i : Nat) : ∃ j, i ≤ j ∧ (e.atTime j).view.joined = true := by
  cases h : (e.atTime i).view.joined with
  | true => exact ⟨i,Nat.le_refl _,h⟩
  | false =>
    obtain ⟨j,le,step⟩ := fair i (progress workers capacity (reachable e i) h)
    have bound := nonincreasing e le
    have dec := decreases step
    obtain ⟨l,hl,done⟩ := terminates workers capacity e fair (j+1)
    exact ⟨l,by grind,done⟩
termination_by rank (e.atTime i)
decreasing_by grind

end Aeneas.Concurrent.Monitor
