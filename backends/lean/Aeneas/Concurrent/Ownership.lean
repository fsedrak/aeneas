module
public import Aeneas.Concurrent.Increments
public import Aeneas.Concurrent.Many
@[expose] public section
open Aeneas Aeneas.Std
namespace Aeneas.Concurrent

theorem loop_add (x k : U64) (bound : x.val + k.val < 2^64) :
    increments.«repeat» x k ⦃ y => y.val = x.val + k.val ⦄ := by
  unfold increments.«repeat» increments.repeat_loop
  refine loop.spec_decr_nat (fun s : U64 × U64 => s.2.val)
    (fun s => s.1.val + s.2.val = x.val + k.val) _ _ _ ?_ rfl
  rintro ⟨v,n⟩ h
  simp only [increments.repeat_loop.body, increments.bump] at *
  split <;> step*

def family (x k : U64) (n : Nat) : Many :=
  ⟨.ok x, List.replicate n (fun v => increments.«repeat» v k), List.range n⟩

theorem family_adds (x k : U64) (n : Nat) : (family x k n).Adds k.val := by
  intro f h
  simp [family] at h
  rw [h.2]
  exact fun v => loop_add v k

theorem total {x k : U64} {n : Nat} {z}
    (safe : x.val + n * k.val < 2^64) (run : (family x k n).Returns z) :
    z.val = x.val + n * k.val := by
  have size : (family x k n).workers.length = n := List.length_replicate ..
  simpa [size] using Many.counter (family_adds x k n) (x := x) rfl run (by simpa [size])

end Aeneas.Concurrent

namespace Aeneas.Concurrent
/-- Construct a successful execution for every permutation, including n = 0. -/
theorem executes (x k : U64) (n : Nat) (order : List Nat)
    (valid : ∀ i ∈ order, i < n) (v : U64) (safe : v.val + order.length * k.val < 2^64) :
    ∃ z, (family x k n).Run order v z := by
  induction order generalizing v with
  | nil => exact ⟨v, .empty _⟩
  | cons i rest ih =>
    rw [List.length_cons, Nat.succ_mul] at safe
    have h := loop_add v k (by grind)
    generalize eq : increments.«repeat» v k = res at h
    cases res using Result.cases with
    | ret y =>
      rw [WP.spec_ok] at h
      obtain ⟨z, run⟩ := ih (fun j hj => valid j (by simp [hj])) y (by grind)
      refine ⟨z, .next (f := fun u => increments.«repeat» u k) ?_ ?_ run⟩
      · simp [family, valid i (by simp)]
      · assumption
    | vis | div => simp at h

inductive Status where
  | fresh
  | running (allocation : Nat)
  | done (ok : Bool)
  | consumed
  deriving DecidableEq

structure Lock where
  value : U64
  owner : Option Nat := none
  poisoned : Bool := false

structure Machine where
  threads : Nat → Status
  cells : Nat → Lock

namespace Machine
def set {α : Type} (m : Nat → α) (i : Nat) (v : α) := fun j => if j = i then v else m j

def owns (s : Machine) (i a : Nat) :=
  s.threads i = .running a ∧ (s.cells a).owner = some i

def finish (s : Machine) (i a : Nat) (y : U64) (ok : Bool) : Machine :=
  ⟨set s.threads i (.done ok), set s.cells a ⟨y, none, !ok⟩⟩

inductive Step : Machine → Machine → Prop where
  | spawn (s : Machine) (i a) : s.threads i = .fresh →
      Step s {s with threads := set s.threads i (.running a)}
  | acquire (s : Machine) (i a) : s.threads i = .running a →
      (s.cells a).owner = none → (s.cells a).poisoned = false →
      Step s {s with cells := set s.cells a {(s.cells a) with owner := some i}}
  | poisoned (s : Machine) (i a) : s.threads i = .running a →
      (s.cells a).owner = none → (s.cells a).poisoned = true →
      Step s {s with threads := set s.threads i (.done false)}
  | release (s : Machine) (i a k y) : s.owns i a →
      increments.«repeat» (s.cells a).value k = .ok y → Step s (s.finish i a y true)
  | unwind (s : Machine) (i a) : s.owns i a →
      Step s (s.finish i a (s.cells a).value false)
  | join (s : Machine) (i ok) : s.threads i = .done ok →
      Step s {s with threads := set s.threads i .consumed}

theorem exclusive {s : Machine} {i j a} (h : s.owns i a) (g : s.owns j a) : i = j :=
  Option.some.inj (h.2.symm.trans g.2)

theorem visible (s : Machine) (i a y ok) :
    (s.finish i a y ok).cells a = ⟨y,none,!ok⟩ ∧
    (s.finish i a y ok).threads i = .done ok := by simp [finish, set]

theorem other_lock (s : Machine) (i a b y ok) (ne : b ≠ a) :
    (s.finish i a y ok).cells b = s.cells b := by simp [finish, set, ne]

theorem mutation {s t : Machine} (step : Step s t) (a : Nat)
    (changed : (t.cells a).value ≠ (s.cells a).value) : ∃ i, s.owns i a := by
  cases step <;> simp [finish, set] at changed
  all_goals split at changed <;> grind

theorem consumed {s t : Machine} (step : Step s t) (i : Nat)
    (closed : s.threads i = .consumed) : t.threads i = .consumed := by
  cases step <;> simp [finish, set, owns] at * <;> grind

theorem capture {s t : Machine} (step : Step s t) (i a b : Nat)
    (before : s.threads i = .running a) (after : t.threads i = .running b) : a = b := by
  cases step <;> simp [finish, set, owns] at * <;> grind

end Machine
end Aeneas.Concurrent

namespace Aeneas.Concurrent.Machine

/-- Worker i captures allocation at i. Each allocation has its own initial
value and fixed number of increments per worker. -/
structure Group where
  allocation : Nat → Nat
  initial : Nat → U64
  amount : Nat → U64
  size : Nat

namespace Group
def owed (g : Group) (ids : List Nat) (a : Nat) :=
  (ids.map g.allocation).count a * (g.amount a).val

def goal (g : Group) (a : Nat) :=
  (g.initial a).val + g.owed (List.range g.size) a

def initialState (g : Group) : Machine :=
  ⟨fun _ => .fresh, fun a => {value := g.initial a}⟩

/-- Normal runs include interleaved spawn, lock, release and successful join.
A release consumes one pending obligation. A join consumes one handle. -/
inductive Run (g : Group) : Machine → List Nat → List Nat → Prop where
  | init : Run g g.initialState (List.range g.size) (List.range g.size)
  | spawn {s p h} (i) : Run g s p h → i ∈ p → s.threads i = .fresh →
      Run g {s with threads := set s.threads i (.running (g.allocation i))} p h
  | lock {s p h} (i a) : Run g s p h → s.threads i = .running a →
      (s.cells a).owner = none → (s.cells a).poisoned = false →
      Run g {s with cells := set s.cells a {(s.cells a) with owner := some i}} p h
  | release {s h} (pre post i y) : Run g s (pre ++ i :: post) h →
      s.owns i (g.allocation i) →
      increments.«repeat» (s.cells (g.allocation i)).value (g.amount (g.allocation i)) = .ok y →
      Run g (s.finish i (g.allocation i) y true) (pre ++ post) h
  | join {s p h} (i) : Run g s p h → i ∈ h → s.threads i = .done true →
      Run g {s with threads := set s.threads i .consumed} p (h.erase i)

variable {g : Group} {s : Machine} {p h : List Nat}

theorem operational (r : Run g s p h) : Relation.ReflTransGen Step g.initialState s := by
  induction r with
  | init => exact .refl
  | spawn _ _ _ fresh ih => exact ih.tail (.spawn _ _ _ fresh)
  | lock _ _ _ live free clean ih => exact ih.tail (.acquire _ _ _ live free clean)
  | release _ _ _ _ _ own wrote ih => exact ih.tail (.release _ _ _ _ _ own wrote)
  | join _ _ _ done ih => exact ih.tail (.join _ _ _ done)

theorem unique (r : Run g s p h) : p.Nodup := by
    induction r with
    | init => exact List.nodup_range
    | release pre post i _ _ _ _ ih =>
      exact ih.sublist (List.Sublist.append (List.Sublist.refl pre)
        (List.Sublist.cons i (List.Sublist.refl post)))
    | _ => assumption

theorem pending (r : Run g s p h) : ∀ i ∈ p, i ∈ h ∧
    (s.threads i = .fresh ∨ s.threads i = .running (g.allocation i)) := by
  induction r with
  | init => exact fun _ m => ⟨m, Or.inl rfl⟩
  | spawn i _ _ _ ih =>
    intro j m
    obtain ⟨mh,live⟩ := ih j m
    exact ⟨mh, by simp [set]; split <;> grind⟩
  | lock _ _ _ _ _ _ ih => exact ih
  | release pre post i y r own _ ih =>
    intro j m
    have old := unique r
    obtain ⟨mh,live⟩ := ih j (by simp at m ⊢; grind)
    have ne : j ≠ i := by simp [List.nodup_append] at old m; grind
    exact ⟨mh, by simpa [finish,set,ne] using live⟩
  | join i _ _ done ih =>
    intro j m
    obtain ⟨mh,live⟩ := ih j m
    have ne : j ≠ i := by grind
    exact ⟨(List.mem_erase_of_ne ne).mpr mh, by simpa [set,ne] using live⟩

theorem account (r : Run g s p h) (safe : ∀ a, g.goal a < 2^64) (a : Nat) :
    (s.cells a).value.val + g.owed p a = g.goal a := by
  induction r generalizing a with
  | init => rfl
  | spawn _ _ _ _ ih | join _ _ _ _ ih => exact ih a
  | lock _ b _ _ _ _ ih =>
    simp only [set]
    split
    · subst a; exact ih b
    · exact ih a
  | @release s h pre post i y _ _ wrote ih =>
    have eq := ih a
    by_cases same : a = g.allocation i
    · subst a
      have cost : g.owed (pre ++ i :: post) (g.allocation i) =
          g.owed (pre ++ post) (g.allocation i) + (g.amount (g.allocation i)).val := by
        simp [owed, Nat.add_mul, Nat.succ_mul]
        grind
      rw [cost] at eq
      have bound := safe (g.allocation i)
      have add := loop_add (s.cells (g.allocation i)).value (g.amount (g.allocation i)) (by grind)
      rw [wrote, WP.spec_ok] at add
      simp only [finish, set, ite_true]
      grind
    · simpa [finish,set,same,owed, Ne.symm same] using eq

theorem all_joined (r : Run g s p []) (safe : ∀ a, g.goal a < 2^64) (a : Nat) :
    (s.cells a).value.val = g.goal a := by
  have empty : p = [] := List.eq_nil_iff_forall_not_mem.mpr fun i m => by
    have := (pending r i m).1
    simp at this
  simpa [empty, owed] using account r safe a

end Group
end Aeneas.Concurrent.Machine

namespace Aeneas.Concurrent

theorem fits_spec (x k : U64) :
    increments.fits x k ⦃ ok => ok = true ↔ x.val + k.val < 2^64 ⦄ := by
  unfold increments.fits
  step*
  · exact x.hrBounds
  · simp only [decide_eq_true_eq, UScalar.le_equiv]
    have max : U64.rMax = 18446744073709551615 := by rfl
    grind

theorem ranked (x y : U64) (ok : increments.ordered x y = .ok true) :
    x.val < y.val := by
  simp [increments.ordered] at ok
  agrind

theorem ordered_no_cycle (waits : Nat → Nat → Prop) (rank : Nat → U64)
    (accepted : ∀ i j, waits i j → increments.ordered (rank i) (rank j) = .ok true)
    (i : Nat) : ¬ Relation.TransGen waits i i :=
  no_cycle waits (fun j => (rank j).val)
    (fun a b h => ranked _ _ (accepted a b h)) i

def twoLocks : Machine.Group :=
  ⟨fun i => i % 2, fun a => if a = 0 then 5#u64 else 11#u64,
   fun a => if a = 0 then 4#u64 else 7#u64, 6⟩

theorem two_results {s p} (run : Machine.Group.Run twoLocks s p []) :
    (s.cells 0).value.val = 17 ∧ (s.cells 1).value.val = 32 := by
  have safe : ∀ a, twoLocks.goal a < 2^64 := by
    intro a
    by_cases h : a = 0
    · subst a; decide
    by_cases k : a = 1
    · subst a; decide
    simp [Machine.Group.goal, Machine.Group.owed, twoLocks, List.range_succ,
      h, Ne.symm h, Ne.symm k]
  exact ⟨Machine.Group.all_joined run safe 0, Machine.Group.all_joined run safe 1⟩

end Aeneas.Concurrent

namespace Aeneas.Concurrent.Machine.Group

theorem can_commit {g : Group} {s : Machine} {h i p}
    (r : Run g s (i :: p) h) (safe : ∀ a, g.goal a < 2^64) :
    let v := (s.cells (g.allocation i)).value
    let k := g.amount (g.allocation i)
    increments.fits v k = .ok true ∧ ∃ y, increments.«repeat» v k = .ok y := by
  have balance := account r safe (g.allocation i)
  have bound := safe (g.allocation i)
  simp [owed, Nat.succ_mul] at balance
  have enough : (s.cells (g.allocation i)).value.val + (g.amount (g.allocation i)).val < 2^64 :=
    by grind
  constructor
  · have ok := fits_spec (s.cells (g.allocation i)).value (g.amount (g.allocation i))
    generalize increments.fits _ _ = res at ok ⊢
    cases res using Result.cases with
    | ret b =>
      rw [WP.spec_ok] at ok
      rw [ok.mpr enough]
    | vis | div => simp at ok
  · have ok := loop_add _ _ enough
    generalize eq : increments.«repeat» _ _ = res at ok
    cases res using Result.cases with
    | ret b => exact ⟨b, rfl⟩
    | vis | div => simp at ok

/-- A serial successful schedule witnesses non-vacuity for every finite group.
Safety above quantifies over all interleavings, independent of this witness. -/
theorem feasible (g : Group) (safe : ∀ a, g.goal a < 2^64) :
    ∃ s, Run g s [] [] := by
  suffices go : ∀ (p : List Nat) (s : Machine), Run g s p p →
      (∀ i ∈ p, s.threads i = .fresh) →
      (∀ a, (s.cells a).owner = none ∧ (s.cells a).poisoned = false) →
      ∃ t, Run g t [] [] from
    go _ _ .init (fun _ _ => rfl) (fun _ => ⟨rfl,rfl⟩)
  intro p
  induction p with
  | nil => exact fun s r _ _ => ⟨s,r⟩
  | cons i p ih =>
    intro s r fresh free
    have start := Run.spawn i r (by simp) (fresh i (by simp))
    have held := Run.lock i (g.allocation i) start (by simp [set])
      (free _).1 (free _).2
    obtain ⟨_,y,write⟩ := can_commit held safe
    have done := Run.release [] p i y held (by simp [owns,set]) write
    have joined := Run.join i done (by simp) (by simp [finish,set])
    simp only [List.nil_append, List.erase_cons_head] at joined
    refine ih _ joined ?_ ?_
    · intro j mem
      have ne : j ≠ i := by
        have nd := List.nodup_cons.mp (unique r)
        grind
      simpa [set,finish,ne] using fresh j (by simp [mem])
    · intro a
      simp only [finish,set]
      split
      · exact ⟨rfl,rfl⟩
      · exact free a

end Aeneas.Concurrent.Machine.Group
