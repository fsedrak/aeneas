module
public import Aeneas.Concurrent.Monitor
@[expose] public section
namespace Aeneas.Concurrent.Monitor
variable {α : Type} {n k : Nat} {jobs : List α} {v : View α} {s : State α}

/-- Channel restricted to a single input stream, n reusable workers,
    successful processing, and a join after the closed queue drains. -/
inductive Model (n k : Nat) (jobs : List α) : View α → Prop where
  | start : Model n k jobs {todo := jobs}
  | send {v : View α} (x xs) : Model n k jobs v → v.todo = x :: xs → v.pool.closed = false →
      v.pool.queued.length < k → Model n k jobs (v.put x xs)
  | take {v : View α} (x xs) : Model n k jobs v → v.pool.queued = x :: xs →
      v.pool.active.length < n → Model n k jobs (v.take x xs)
  | finish {v : View α} (x pre post) : Model n k jobs v → v.pool.active = pre ++ x :: post →
      Model n k jobs (v.finish x pre post)
  | close {v : View α} : Model n k jobs v → v.todo = [] → v.pool.closed = false → Model n k jobs v.shut
  | join {v : View α} : Model n k jobs v → v.pool.closed = true → v.pool.queued = [] →
      v.pool.active = [] → v.joined = false → Model n k jobs v.join

theorem channel (h : Model n k jobs v) : Pool.Reach k v.pool := by
  induction h with
  | start => exact .init
  | send x xs _ _ a b ih => exact .next ih (.send _ x a b)
  | take x xs _ a _ ih => exact .next ih (.take _ x xs a)
  | finish x pre post _ a ih => exact .next ih (.finish _ x pre post a)
  | close _ _ _ ih => exact .next ih (.close _)
  | join _ _ _ _ _ ih => exact ih

theorem forward (h : Runs fifo Eq n k jobs s) : Model n k jobs s.view := by
  induction h with
  | start => exact .start
  | pause _ _ ih => exact ih
  | fire _ step ih =>
    cases step with
    | send v sleep x xs a b _ d =>
      have bound := Pool.bounded (channel ih)
      apply Model.send x xs ih a b
      simp [Guard.blocks,fifo] at d
      exact Nat.lt_of_le_of_ne bound d
    | take v sleep x xs a b _ => exact .take x xs ih a (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) b)
    | finish v sleep x y pre post a e => subst y; exact .finish x pre post ih a
    | close v sleep a b _ => exact .close ih a b
    | join v sleep a b c _ d _ => exact .join ih a b c d

/-- Realize every model prefix by scheduling only ready threads. -/
theorem backward (h : Model n k jobs v) : Runs fifo Eq n k jobs ⟨v,{}⟩ := by
  induction h with
  | start => exact .start
  | send x xs _ a b c ih => exact .fire ih (.send _ _ x xs a b rfl (Nat.ne_of_lt c))
  | take x xs _ a b ih =>
    exact .fire ih (.take _ _ x xs a b (by simp [fifo,Guard.blocks,a]))
  | finish x pre post _ a ih => exact .fire ih (.finish _ _ x x pre post a rfl)
  | close _ a b ih => exact .fire ih (.close _ _ a b rfl)
  | join _ a b c d ih => exact .fire ih (.join _ _ a b c rfl d (by simp [fifo,Guard.blocks]))

theorem history (h : Model n k jobs v) :
    v.pool.accepted ++ v.todo = jobs ∧ v.pool.abandoned = [] ∧
    (v.pool.closed = true → v.todo = []) ∧
    (v.joined = true → v.pool.closed = true ∧ v.pool.queued = [] ∧ v.pool.active = []) := by
  induction h <;> simp_all [View.put,View.take,View.finish,View.shut,View.join] <;> grind

/-- Dequeued occurrences form a prefix of the input, even when
    completions reorder them. The rest is exactly the queue and producer tail. -/
theorem fifo_prefix (h : Model n k jobs v) :
    ∃ taken, jobs = taken ++ (v.pool.queued ++ v.todo) ∧
      taken.Perm (v.pool.active ++ v.pool.completed) := by
  induction h with
  | start => exact ⟨[],rfl,.refl _⟩
  | send x xs _ todo _ _ ih =>
    obtain ⟨taken,hist,perm⟩ := ih
    exact ⟨taken,by simpa [View.put,todo] using hist,perm⟩
  | take x xs _ q _ ih =>
    obtain ⟨taken,hist,perm⟩ := ih
    refine ⟨taken ++ [x],by simpa [View.take,q] using hist,?_⟩
    apply (List.perm_middle (l₁ := taken) (l₂ := []) (a := x)).trans
    simpa [View.take] using perm.cons x
  | finish x pre post _ a ih =>
    obtain ⟨taken,hist,perm⟩ := ih
    refine ⟨taken,hist,perm.trans ?_⟩
    simp only [View.finish,a,List.append_assoc,List.cons_append]
    exact List.Perm.append_left _ List.perm_middle.symm
  | close _ _ _ ih => exact ih
  | join _ _ _ _ _ ih => exact ih

theorem accounting [DecidableEq α] (h : Model n k jobs v) (x : α) :
    v.pool.queued.length ≤ k ∧
    jobs.count x = v.todo.count x + v.pool.queued.count x +
      v.pool.active.count x + v.pool.completed.count x := by
  have reach := channel h
  refine ⟨Pool.bounded reach, ?_⟩
  have hist := history h
  rw [← hist.1,List.count_append,Pool.conserved reach]
  simp [Pool.tickets,hist.2.1]
  grind

theorem exact_report [DecidableEq α] (h : Model n k jobs v) (done : v.joined = true) (x : α) :
    v.pool.completed.reverse.count x = jobs.count x := by
  obtain ⟨_,_,closed,joined⟩ := history h
  obtain ⟨a,b,c⟩ := joined done
  simpa [closed a,b,c] using (accounting h x).2.symm

/-- Every sleeping participant still has a false readiness predicate.
    This is where the three broadcasts are required. -/
def Waiting (n k : Nat) (s : State α) :=
  (s.sleep.writer = true → s.view.pool.queued.length = k ∧ s.view.todo ≠ []) ∧
  (s.sleep.readers ≠ 0 → s.view.pool.queued = [] ∧ s.view.pool.closed = false) ∧
  s.view.pool.active.length + s.sleep.readers ≤ n

theorem waiting (h : Runs fifo Eq n k jobs s) : Waiting n k s := by
  induction h with
  | start => simp [Waiting,initial]
  | pause _ step ih =>
    cases step <;> simp_all [Waiting,Guard.blocks,fifo] <;> grind
  | fire _ step ih =>
    cases step <;>
      simp_all [Waiting,Sleep.notify,fifo,View.put,View.take,View.finish,View.shut,View.join] <;> grind

end Aeneas.Concurrent.Monitor
