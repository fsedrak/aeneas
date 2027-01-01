module
public import Aeneas.Concurrent.BatchProgram
public import Aeneas.Concurrent.BatchRoute
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Batch

abbrev Reply := Option U32 × Option U32
abbrev Report := List U32 × List Reply × List U32

/-- Independently imported effects, grouped by thread rather than instruction
position. The count on the barrier must agree with the range upper bound. -/
structure Source where
  count : Bound
  cap : Bound
  barrier : Bound
  parent : List Event
  worker : List Event
  mapper : List Event
  deriving DecidableEq

def wellFormed (b : Source) :=
  b.count = b.barrier ∧
  b.parent = [.admit,.share,.next,.range,.spawn,.push,.repeat,.consume,.collect,.unique,.remaining] ∧
  b.worker = [.lock,.pop,.unlock,.wait,.route] ∧ b.mapper = [.join,.unwrap]

def Linked (b : Source) (p : Program) :=
  wellFormed b ∧ p = ⟨b.count,b.cap,protocol⟩

def reply (cancel : U32) (lose : Bool) : Option U32 → Reply
  | none => (none, none)
  | some x => if x = cancel then (none,some x)
              else (if lose then none else some x,none)

theorem route_spec (job : Option U32) (cancel : U32) (lose : Bool) :
    batch_route.route job cancel lose = .ok (reply cancel lose job) := by
  cases lose <;> cases job <;> simp [batch_route.route,reply] <;> split <;> simp_all

/-- Join results in spawn order. The schedule gives each handle its rank
in the serialization of the mutex. -/
def gather (q : List U32) (order : List Nat) (cancel : U32) (lose : Bool) :
    List Nat → Result (List Reply)
  | [] => .ok []
  | i :: rest => do
    let r ← batch_route.route q[order.idxOf i]? cancel lose
    let rs ← gather q order cancel lose rest
    Result.ok (r :: rs)

theorem gather_spec (q : List U32) (order : List Nat) (cancel : U32) (lose : Bool)
    (ids : List Nat) (members : ids ⊆ order) :
    gather q order cancel lose ids =
      .ok ((ids.map (pop order q)).map (reply cancel lose)) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have mem : i ∈ order := members (by simp)
    have tail : ids ⊆ order := fun _ h => members (by simp [h])
    simp [gather,route_spec,ih tail,← pop_index order q mem]

def execute (p : Program) (workers capacity : Nat) (jobs : List U32)
    (cancel : U32) (lose : Bool) (order : List Nat) : Result Report := do
  if p.events = protocol then
    let q := jobs.take (p.capacity.eval workers capacity)
    let n := p.workers.eval workers capacity
    let replies ← gather q order cancel lose (List.range n)
    Result.ok (jobs.drop (p.capacity.eval workers capacity),replies,q.drop n)
  else .fail .panic

/-- Source-level contract: split at min(capacity,len), give each successful
pop to its owner, and join all handles even when the queue runs dry. -/
def observe (n k : Nat) (jobs : List U32) (cancel : U32) (lose : Bool)
    (order : List Nat) : Report :=
  let cut := min k jobs.length
  (jobs.drop cut, ((List.range n).map (pop order (jobs.take cut))).map (reply cancel lose),
    (jobs.take cut).drop n)

theorem split_spec {α} (jobs : List α) (k : Nat) :
    jobs.take (min k jobs.length) = jobs.take k ∧ jobs.drop (min k jobs.length) = jobs.drop k := by
  by_cases h : k ≤ jobs.length
  · simp [Nat.min_eq_left h]
  · have le : jobs.length ≤ k := by grind
    simp [Nat.min_eq_right le, List.take_of_length_le le,List.drop_eq_nil_of_le le]

theorem simulate {b p} (link : Linked b p) (w k : Nat) (jobs : List U32)
    (cancel : U32) (lose : Bool) (s : Schedule (b.count.eval w k)) :
    execute p w k jobs cancel lose s.acquire =
      .ok (observe (b.count.eval w k) (b.cap.eval w k) jobs cancel lose s.acquire) := by
  obtain ⟨_,rfl⟩ := link
  have sub : List.range (b.count.eval w k) ⊆ s.acquire :=
    fun _ h => s.workers.mem_iff.mpr h
  have split := split_spec jobs (b.cap.eval w k)
  simp [execute,observe,split.1,split.2,gather_spec _ _ _ _ _ sub]

def Results (p : Program) (w k : Nat) (jobs : List U32)
    (cancel : U32) (lose : Bool) (r : Report) :=
  ∃ s : Schedule (p.workers.eval w k), execute p w k jobs cancel lose s.acquire = .ok r

def SourceResults (b : Source) (w k : Nat) (jobs : List U32)
    (cancel : U32) (lose : Bool) (r : Report) :=
  wellFormed b ∧ ∃ s : Schedule (b.count.eval w k),
    r = observe (b.count.eval w k) (b.cap.eval w k) jobs cancel lose s.acquire

theorem correspondence {b p} (link : Linked b p) (w k : Nat) (jobs : List U32)
    (cancel : U32) (lose : Bool) (r : Report) :
    SourceResults b w k jobs cancel lose r ↔ Results p w k jobs cancel lose r := by
  have eq := link.2
  subst p
  constructor
  · rintro ⟨_,s,rfl⟩
    exact ⟨s, simulate link w k jobs cancel lose s⟩
  · rintro ⟨s,h⟩
    rw [simulate link w k jobs cancel lose s] at h
    exact ⟨link.1,s,(Result.ok_injective h).symm⟩

end Aeneas.Concurrent.Batch

namespace Aeneas.Concurrent.Batch

def cancels (c : U32) (x : U32) := decide (x = c)

/-- Dropping the notification does not undo completion. -/
theorem projections (xs : List (Option U32)) (c : U32) (lost : Bool) :
    ((xs.map (reply c lost)).filterMap Prod.fst =
      if lost then [] else (xs.filterMap id).filter (fun x => !cancels c x)) ∧
    ((xs.map (reply c lost)).filterMap Prod.snd =
       (xs.filterMap id).filter (cancels c)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih
    simp only [List.map_cons,List.filterMap_cons,a,b]
    cases x with
    | none => simp [reply]
    | some x =>
      by_cases h : x = c <;> cases lost <;> simp [reply,cancels,h]

def Matches (k n : Nat) (jobs : List U32) (lost : Bool) (r : Report) (t : Pool U32) :=
  Pool.Reach k t ∧ t.closed = true ∧ t.active = [] ∧
  t.accepted ++ r.1 = jobs ∧ t.queued = r.2.2 ∧ r.2.1.length = n ∧
  (r.2.1.filterMap Prod.fst).Perm (if lost then [] else t.completed) ∧
  (r.2.1.filterMap Prod.snd).Perm t.abandoned

theorem matches_model {n} (s : Schedule n) (k : Nat) (jobs : List U32)
    (cancel : U32) (lose : Bool) :
    Matches k n jobs lose (observe n k jobs cancel lose s.acquire)
      (terminal s k jobs (cancels cancel)) := by
  have split := split_spec jobs k
  have len : s.acquire.length = n := by simpa using s.workers.length_eq
  have eq : observe n k jobs cancel lose s.acquire =
      (jobs.drop k, (slots s.acquire (jobs.take k)).map (reply cancel lose), (jobs.take k).drop n) := by
    simp only [observe,split.1,split.2,slots,len]
  rw [eq]
  obtain ⟨size,assign⟩ := joined s (jobs.take k)
  refine ⟨terminal_reachable .., rfl, rfl, List.take_append_drop ..,rfl,
    (List.length_map ..).trans size, ?_, ?_⟩
  · rw [(projections _ _ _).1]
    cases lose
    · have perm := s.complete.symm.filterMap (pop s.acquire (jobs.take k))
      have ordered := perm.filter (fun x => !cancels cancel x)
      simpa [terminal,settle,afterPops,slots,len] using
        ordered.trans (List.reverse_perm _).symm
    · exact .refl _
  · rw [(projections _ _ _).2]
    have perm := s.complete.symm.filterMap (pop s.acquire (jobs.take k))
    have ordered := perm.filter (cancels cancel)
    simpa [terminal,settle,afterPops,slots,len] using
      ordered.trans (List.reverse_perm _).symm

theorem end_to_end {b p} (link : Linked b p) (w k : Nat) (jobs : List U32)
    (cancel : U32) (lose : Bool) (r : Report) :
    Results p w k jobs cancel lose r ↔
      SourceResults b w k jobs cancel lose r ∧
      ∃ t, Matches (b.cap.eval w k) (b.count.eval w k) jobs lose r t := by
  rw [← correspondence link]
  constructor
  · intro h
    refine ⟨h, ?_⟩
    obtain ⟨_,s,rfl⟩ := h
    exact ⟨_, matches_model s _ _ _ _⟩
  · exact And.left

theorem feasible {b p} (link : Linked b p) (w k : Nat) (jobs : List U32)
    (cancel : U32) (lose : Bool) : ∃ r, Results p w k jobs cancel lose r := by
  let s := Schedule.serial (b.count.eval w k)
  refine ⟨observe (b.count.eval w k) (b.cap.eval w k) jobs cancel lose s.acquire, ?_⟩
  exact (correspondence link w k jobs cancel lose _).mp ⟨link.1,s,rfl⟩

end Aeneas.Concurrent.Batch
