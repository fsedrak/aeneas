module
public import Aeneas
@[expose] public section

open Aeneas.Std

namespace Aeneas.Concurrent

structure Many where
  initial : Result U64
  workers : List (U64 → Result U64)
  joins : List Nat

namespace Many

/-- Each acquired mutex serializes one pure critical section. Completion
consumes a worker ID. Reordering sections is permitted, repeating one is not. -/
inductive Run (p : Many) : List Nat → U64 → U64 → Prop where
  | empty (v) : Run p [] v v
  | next {i rest f x y z} : p.workers[i]? = some f →
      f x = .ok y → Run p rest y z → Run p (i :: rest) x z

def Returns (p : Many) (z : U64) :=
  ∃ x order, p.initial = .ok x ∧ p.joins.Perm (List.range p.workers.length) ∧
    order.Perm p.joins ∧ p.Run order x z

def Adds (p : Many) (k : Nat) :=
  ∀ f ∈ p.workers, ∀ x : U64, x.val + k < 2^64 →
    f x ⦃ y => y.val = x.val + k ⦄

theorem count {p : Many} {k : Nat} (spec : p.Adds k) {order x z}
    (run : p.Run order x z) (bound : x.val + order.length * k < 2^64) :
    z.val = x.val + order.length * k := by
  induction run with
  | empty => simp
  | @next i rest f x y z found wrote _ ih =>
    rw [List.length_cons, Nat.succ_mul] at bound ⊢
    have safe : x.val + k < 2^64 := by grind
    have add := spec f (List.mem_of_getElem? found) x safe
    rw [wrote, WP.spec_ok] at add
    have sub : y.val + rest.length * k < 2^64 := by grind
    rw [ih sub, add]
    grind

theorem counter {p : Many} {k : Nat} (spec : p.Adds k) {x z}
    (init : p.initial = .ok x) (r : p.Returns z)
    (bound : x.val + p.workers.length * k < 2^64) :
    z.val = x.val + p.workers.length * k := by
  obtain ⟨y, order, eq, all, perm, steps⟩ := r
  have same := Result.ok_injective (init.symm.trans eq)
  subst y
  have len := (perm.trans all).length_eq
  rw [List.length_range] at len
  rw [← len] at bound ⊢
  exact count spec steps bound

/-- Every prefix of a bound-respecting schedule admits its next update. -/
theorem safe_next {p : Many} {k : Nat} (spec : p.Adds k) {i : Nat} {f}
    (found : p.workers[i]? = some f) (x : U64) (bound : x.val + k < 2^64) :
    f x ⦃ y => y.val = x.val + k ⦄ :=
  spec f (List.mem_of_getElem? found) x bound

end Many

/-- A guard is an exclusive capability per allocation. -/
abbrev Owners := Nat → Option Nat

def transfer (o : Owners) (lock : Nat) (next : Option Nat) : Owners :=
  fun k => if k = lock then next else o k

theorem frame (o : Owners) {i j : Nat} (h : i ≠ j) (next : Option Nat) :
    transfer o j next i = o i := by simp [transfer, h]

theorem independent (o : Owners) {i j : Nat} (h : i ≠ j) (a b : Option Nat) :
    transfer (transfer o i a) j b = transfer (transfer o j b) i a := by
  funext k
  unfold transfer
  split <;> split <;> grind

/-- Each edge in the wait graph must strictly increase the lock rank. -/
theorem no_cycle (waits : Nat → Nat → Prop) (rank : Nat → Nat)
    (ordered : ∀ i j, waits i j → rank i < rank j) (i : Nat) :
    ¬ Relation.TransGen waits i i := by
  have inc : ∀ {a b}, Relation.TransGen waits a b → rank a < rank b := by
    intro a b path
    induction path with
    | single edge => exact ordered _ _ edge
    | tail _ edge ih => exact Nat.lt_trans ih (ordered _ _ edge)
  exact fun cycle => Nat.lt_irrefl _ (inc cycle)

end Aeneas.Concurrent

namespace Aeneas.Concurrent

/-- A schedule contains one occurrence per successful guard release.
Each worker owes exactly k unit increments. Scheduling may freely interleave them. -/
def obligations (n k : Nat) :=
  (List.range n).flatMap (fun i => List.replicate k i)

theorem obligation_count (n k : Nat) : (obligations n k).length = n * k := by
  induction n with
  | zero => simp [obligations]
  | succ n ih => simp [obligations, List.range_succ, Nat.succ_mul] at ih ⊢

theorem repeated {p : Many} (spec : p.Adds 1) {order x z k}
    (covers : List.Perm order (obligations p.workers.length k))
    (run : p.Run order x z) (bound : x.val + p.workers.length * k < 2^64) :
    z.val = x.val + p.workers.length * k := by
  have size := covers.length_eq
  rw [obligation_count] at size
  simpa [size] using Many.count spec run (by simpa [size])

/-- Projection to each disjoint lock discards unrelated releases. -/
theorem independent_counts {p q : Many} (a : p.Adds 1) (b : q.Adds 1)
    {u v x y m n k l} (hu : List.Perm u (obligations p.workers.length k))
    (hv : List.Perm v (obligations q.workers.length l))
    (ru : p.Run u x m) (rv : q.Run v y n)
    (sx : x.val + p.workers.length * k < 2^64)
    (sy : y.val + q.workers.length * l < 2^64) :
    (m.val,n.val) = (x.val + p.workers.length * k,y.val + q.workers.length * l) :=
  Prod.ext (repeated a hu ru sx) (repeated b hv rv sy)

/-- Two different serializations may give different answers. -/
def orderedPair : Many := ⟨.ok 0#u64, [fun x => x + 1#u64, fun _ => .ok 7#u64], [0,1]⟩

private theorem increment (x y : U64) (small : x.val ≤ 7) (eq : y.val = x.val + 1) :
    x + 1#u64 = Result.ok y := by
  have h : x + 1#u64 ⦃ z => z.val = x.val + 1 ⦄ := by step*
  generalize x + 1#u64 = result at h ⊢
  cases result using Result.cases with
  | ret z =>
    rw [WP.spec_ok] at h
    exact congrArg Result.ok (UScalar.eq_of_val_eq (h.trans eq.symm))
  | vis | div => simp at h

theorem order_matters : orderedPair.Returns 7#u64 ∧ orderedPair.Returns 8#u64 := by
  constructor
  · exact ⟨0#u64, [0,1], rfl, .refl _, .refl _,
      .next (f := fun x => x + 1#u64) rfl (y := 1#u64) (increment 0#u64 1#u64 (by decide) rfl)
        (.next (f := fun _ => .ok 7#u64) rfl rfl (.empty _))⟩
  · exact ⟨0#u64, [1,0], rfl, .refl _, .swap _ _ _,
      .next (f := fun _ => .ok 7#u64) rfl rfl
        (.next (f := fun x => x + 1#u64) rfl (y := 8#u64) (increment 7#u64 8#u64 (by decide) rfl) (.empty _))⟩

end Aeneas.Concurrent
