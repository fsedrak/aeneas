module
public import Aeneas.Concurrent.RecoverySteps
public import Aeneas.Concurrent.RecoveryProcess
public import Aeneas.Concurrent.RecoveryProgram
@[expose] public section
open Aeneas.Std Aeneas.Concurrent Aeneas.Concurrent.Monitor
namespace Aeneas.Concurrent.Recovery

abbrev Job := U32 × U32 × U32 × U32
abbrev Report := Receipt Job U32

def key (j : Job) := j.1
def payload (j : Job) := j.2.1
def failures (j : Job) := j.2.2.1.val
def budget (j : Job) := j.2.2.2.val
def succeeds (j : Job) := decide (failures j ≤ budget j)

/-- Read a successful pure computation through its Result equality.
    The totality proof excludes divergence and Aeneas errors. -/
theorem total (j : Job) (a : U32) :
    ∃ pair, recovery_process.process j a = .ok pair := by
  obtain ⟨id,x,f,b⟩ := j
  unfold recovery_process.process
  exact ⟨_,rfl⟩

noncomputable def child (j : Job) (i : Nat) : Option U32 :=
  if h : i < 2^UScalarTy.U32.numBits then
    let pair := (total j (UScalar.ofNatCore i h)).choose
    if pair.1 then some pair.2 else none
  else none

noncomputable def worker : Worker Job U32 := ⟨budget,child⟩

/-- Independent closed-form specification of the final log entry. -/
def expected (j : Job) : Report :=
  (j,if succeeds j then some (payload j) else none,min (failures j) (budget j))

theorem child_spec (j : Job) (i : Nat) (bound : i ≤ budget j) :
    child j i = if failures j ≤ i then some (payload j) else none := by
  obtain ⟨id,x,f,b⟩ := j
  let j : Job := (id,x,f,b)
  have hi := Nat.lt_of_le_of_lt bound j.2.2.2.hBounds
  have eq := (total j (UScalar.ofNatCore i hi)).choose_spec
  have val : (decide (f.val ≤ i),x) = (total j (UScalar.ofNatCore i hi)).choose := by
    apply Result.ok_injective
    rw [← eq]
    simp [recovery_process.process,j]
  unfold child
  rw [dite_eq_left hi]
  dsimp only
  rw [← val]
  simp [failures,payload]
  split <;> grind

theorem receipt_spec (j : Job) : worker.receipt j = expected j := by
  let r := retry child j 0 (budget j)
  have trace : Attempts child j 0 (budget j) r := attempts_iff.mpr rfl
  obtain ⟨_,bound,final,last,prior⟩ := retry_bounds trace
  rw [Nat.zero_add] at bound
  rw [child_spec j _ bound] at final
  have upper : r.2 ≤ failures j := by
    by_cases e : failures j < r.2
    · have earlier := prior (failures j) (Nat.zero_le _) e
      rw [child_spec j _ (by grind), ite_eq_left (Nat.le_refl _)] at earlier
      contradiction
    · grind
  change (j,r) = _
  unfold expected succeeds
  change (j,r.1,r.2) = _
  simp only [decide_eq_true_eq]
  grind

/-- The stream monitor counts all published jobs. Channel separates
    successful completions from permanent abandonment. -/
def project (q : Pool Job) : Pool Job :=
  {q with
    completed := q.completed.filter succeeds
    abandoned := q.completed.filter (fun j => !succeeds j)}

variable {n k : Nat} {jobs : List Job} {v : View Job}

theorem channel_projection (h : Model n k jobs v) : Pool.Reach k (project v.pool) := by
  induction h with
  | start => exact .init
  | send x xs _ _ a b ih => exact .next ih (.send _ x a b)
  | take x xs _ a _ ih => exact .next ih (.take _ x xs a)
  | close _ _ _ ih => exact .next ih (.close _)
  | join _ _ _ _ _ ih => exact ih
  | finish x pre post _ a ih =>
    cases e : succeeds x with
    | true =>
      have next := Pool.Reach.next ih (.finish _ x pre post a)
      simpa [project,View.finish,e] using next
    | false =>
      have next := Pool.Reach.next ih (.cancel _ x pre post a)
      simpa [project,View.finish,e] using next

theorem exactly_once (h : Model n k (first key jobs) v) (done : v.joined = true) :
    (v.pool.completed.reverse.map key).Perm ((first key jobs).map key) ∧
    (v.pool.completed.reverse.map key).Nodup := by
  obtain ⟨taken,order,perm⟩ := fifo_prefix h
  obtain ⟨_,_,closed,joined⟩ := history h
  obtain ⟨a,b,c⟩ := joined done
  simp [closed a,b] at order
  rw [← order,c,List.nil_append] at perm
  have all := ((List.reverse_perm _).trans perm.symm).map key
  exact ⟨all,all.nodup_iff.mpr (unique key jobs)⟩

end Aeneas.Concurrent.Recovery
