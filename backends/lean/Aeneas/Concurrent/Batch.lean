module
public import Aeneas.Concurrent.Channel
@[expose] public section
namespace Aeneas.Concurrent.Batch

inductive Bound where
  | workers | capacity | literal (n : Nat)
  deriving DecidableEq

def Bound.eval (w k : Nat) : Bound → Nat
  | .workers => w
  | .capacity => k
  | .literal n => n

inductive Event where
  | admit | share | next | range | spawn | lock | pop | unlock | wait
  | route | push | «repeat» | consume | join | unwrap | collect | unique | remaining
  deriving DecidableEq

structure Program where
  workers : Bound
  capacity : Bound
  events : List Event
  deriving DecidableEq

def protocol : List Event :=
  [.admit,.share,.next,.range,.spawn,.lock,.pop,.unlock,.wait,.route,.push,
   .repeat,.consume,.join,.unwrap,.collect,.unique,.remaining]

/- The i-th handle returns the job it took under the lock. An empty
queue is a successful dequeue with no ticket. -/
variable {α : Type}

/-- Operational FIFO assignment in mutex acquisition order. -/
def pop : List Nat → List α → Nat → Option α
  | [], _, _ => none
  | w :: ws, q, i => if w = i then q.head? else pop ws q.tail i

theorem pop_index (order : List Nat) (q : List α) {i} (h : i ∈ order) :
    pop order q i = q[order.idxOf i]? := by
  induction order generalizing q with
  | nil => simp at h
  | cons w ws ih =>
    by_cases eq : w = i
    · subst w; simp [pop, List.head?_eq_getElem?]
    have mem : i ∈ ws := by simp at h; grind
    simp [pop, eq, List.idxOf_cons, ih q.tail mem]

/-- A schedule assigns exactly one dequeue to every spawned handle.
The barrier permits any finishing order after those dequeues. -/
structure Schedule (n : Nat) where
  acquire : List Nat
  finish : List Nat
  workers : acquire.Perm (List.range n)
  complete : finish.Perm (List.range n)

def Schedule.serial (n : Nat) : Schedule n :=
  ⟨List.range n,List.range n,.refl _,.refl _⟩

def slots (ids : List Nat) (q : List α) :=
  (List.range ids.length).map (fun i => pop ids q i)

private theorem agree {ids : List Nat} {f g : Nat → Option α}
    (h : ∀ i ∈ ids, f i = g i) : ids.filterMap f = ids.filterMap g := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h i (by simp), ih (fun j m => h j (by simp [m]))]

theorem fifo (ids : List Nat) (q : List α) (unique : ids.Nodup) :
    ids.filterMap (pop ids q) = q.take ids.length := by
  induction ids generalizing q with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have tail : ids.filterMap (pop (i :: ids) q) = ids.filterMap (pop ids q.tail) := by
      apply agree
      intro j hj
      have ne : i ≠ j := by grind
      simp [pop,ne]
    rw [List.filterMap_cons,tail,ih _ rest]
    cases q <;> simp [pop]

theorem assigned {n} (s : Schedule n) (q : List α) :
    ((List.range n).filterMap (pop s.acquire q)).Perm (q.take n) := by
  have eq := fifo s.acquire q (s.workers.nodup_iff.mpr List.nodup_range)
  have len := s.workers.length_eq
  rw [List.length_range] at len
  rw [len] at eq
  rw [← eq]
  exact s.workers.symm.filterMap _

theorem fill (q : List α) (k : Nat) (bound : q.length ≤ k) :
    Pool.Reach k {accepted := q, queued := q} := by
  suffices aux : ∀ (rest pre : List α), pre.length + rest.length ≤ k →
      Pool.Reach k {accepted := pre, queued := pre} →
      Pool.Reach k {accepted := pre ++ rest, queued := pre ++ rest} by
    simpa using aux q [] (by simpa) .init
  intro rest
  induction rest with
  | nil => intro pre _ h; simpa
  | cons x rest ih =>
    intro pre h reached
    rw [List.length_cons] at h
    have more := Pool.Reach.next reached (.send _ x rfl (by simp; grind))
    simpa using ih (pre ++ [x]) (by simp; grind) more

def afterPops (q : List α) (n : Nat) : Pool α :=
  {accepted := q, queued := q.drop n, active := (q.take n).reverse, closed := true}

theorem drain (q : List α) (k n : Nat) (bound : q.length ≤ k) :
    Pool.Reach k (afterPops q n) := by
  induction n with
  | zero =>
    simpa [afterPops] using Pool.Reach.next (fill q k bound) (.close _)
  | succ n ih =>
    cases h : q.drop n with
    | nil =>
      have le := List.drop_eq_nil_iff.mp h
      have same : afterPops q (n+1) = afterPops q n := by
        simp [afterPops, List.take_of_length_le le, List.take_of_length_le (show q.length ≤ n+1 by grind),
          List.drop_eq_nil_of_le le,List.drop_eq_nil_of_le (show q.length ≤ n+1 by grind)]
      rw [same]; exact ih
    | cons x xs =>
      have take : q.take (n+1) = q.take n ++ [x] := by
        rw [List.take_add, h]
        simp
      have drop : q.drop (n+1) = xs := by rw [← List.drop_drop, h]; rfl
      have next := Pool.Reach.next ih (.take _ x xs h)
      simpa [afterPops,take,drop] using next

end Aeneas.Concurrent.Batch

namespace Aeneas.Concurrent.Batch
variable {α : Type}

/-- Completion order is independent of the order of lock acquisition.
Each finish consumes one occurrence, including when tickets are equal. -/
def settle (cancel : α → Bool) (order : List α) (s : Pool α) : Pool α :=
  { s with
    active := []
    completed := (order.filter (fun x => !cancel x)).reverse ++ s.completed
    abandoned := (order.filter cancel).reverse ++ s.abandoned }

theorem finishAll {k} (cancel : α → Bool) (order : List α) {s : Pool α}
    (r : Pool.Reach k s) (perm : order.Perm s.active) :
    Pool.Reach k (settle cancel order s) := by
  induction order generalizing s with
  | nil =>
    have empty := List.Perm.nil_eq perm
    have same : settle cancel [] s = s := by
      simp [settle]
      rw [empty]
    rw [same]; exact r
  | cons x tail ih =>
    obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp (perm.mem_iff.mp (by simp : x ∈ x :: tail))
    rw [eq] at perm
    have rest := (perm.trans List.perm_middle).cons_inv
    cases h : cancel x
    · have next := Pool.Reach.next r (.finish _ _ _ _ eq)
      simpa [settle,h] using ih next rest
    · have next := Pool.Reach.next r (.cancel _ _ _ _ eq)
      simpa [settle,h] using ih next rest

def terminal {n} (s : Schedule n) (k : Nat) (jobs : List α) (cancel : α → Bool) :=
  let q := jobs.take k
  settle cancel (s.finish.filterMap (pop s.acquire q)) (afterPops q n)

theorem terminal_reachable {n} (s : Schedule n) (k : Nat) (jobs : List α)
    (cancel : α → Bool) : Pool.Reach k (terminal s k jobs cancel) := by
  apply finishAll cancel _ (drain (jobs.take k) k n (by rw [List.length_take]; exact Nat.min_le_left ..))
  exact ((s.complete.filterMap _).trans (assigned s _)).trans (List.reverse_perm _).symm

/-- The barrier separates all takes from all finishes. Each surviving
handle has one slot, even if the queue ran dry. -/
theorem joined {n} (s : Schedule n) (q : List α) :
    (slots s.acquire q).length = n ∧
    ((slots s.acquire q).filterMap id).Perm (q.take n) := by
  have len := s.workers.length_eq
  rw [List.length_range] at len
  simp only [slots,len,List.length_map,List.length_range,List.filterMap_map,Function.id_comp]
  exact ⟨trivial,assigned s q⟩

end Aeneas.Concurrent.Batch
