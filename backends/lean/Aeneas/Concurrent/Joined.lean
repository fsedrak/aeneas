module
public import Aeneas
@[expose] public section

open Aeneas.Std

namespace Aeneas.Concurrent

/-- Denotation of two spawned closures sharing one Arc<Mutex<u64>>.
The child identities false and true follow spawn order. -/
structure Joined where
  initial : Result U64
  left : U64 → Result U64
  right : U64 → Result U64
  joinRightFirst : Bool

namespace Joined

def worker (p : Joined) (id : Bool) := if id then p.right else p.left

def joins (p : Joined) := [p.joinRightFirst, !p.joinRightFirst]

/-- Normal-path interleavings indexed by remaining spawns, unpublished updates,
remaining joins, the unique live guard, and the protected value. A child may
run before the second spawn. Only the lock owner can publish on guard drop.
Each pure critical section can be collapsed to its release because it cannot
communicate while holding the guard. -/
inductive Reach (p : Joined) :
    List Bool → List Bool → List Bool → Option Bool → U64 → Prop where
  | init {x} : p.initial = .ok x →
      Reach p [false, true] [false, true] p.joins none x
  | spawn {i todo pending js owner x} :
      Reach p (i :: todo) pending js owner x → Reach p todo pending js owner x
  | acquire {todo pending js x i} :
      Reach p todo pending js none x → i ∉ todo → i ∈ pending →
      Reach p todo pending js (some i) x
  | release {todo pending js x y i} :
      Reach p todo pending js (some i) x → p.worker i x = .ok y →
      Reach p todo (pending.erase i) js none y
  | join {pending js owner x i} :
      Reach p [] pending (i :: js) owner x → i ∉ pending →
      Reach p [] pending js owner x

/-- A final locked read returns a value only after both joins. -/
def Returns (p : Joined) (x : U64) := ∃ pending, p.Reach [] pending [] none x

theorem owner_pending {p : Joined} {ts ps js o x}
    (r : p.Reach ts ps js o x) : ∀ i, o = some i → i ∈ ps := by
  induction r with
  | init | release => simp
  | spawn _ ih | join _ _ ih => exact ih
  | acquire _ _ mem => simpa using mem

/-- Each handle has just one outstanding write. Publishing consumes it. -/
theorem pending_unique {p : Joined} {ts ps js o x}
    (r : p.Reach ts ps js o x) : ps.Nodup := by
  induction r with
  | init => simp
  | spawn _ ih | acquire _ _ _ ih | join _ _ ih => exact ih
  | release _ _ ih => exact ih.erase _

theorem published_once {p : Joined} {ts ps js i x}
    (r : p.Reach ts ps js (some i) x) : i ∉ ps.erase i :=
  (pending_unique r).not_mem_erase

theorem pending_join {p : Joined} {ts ps js o x}
    (r : p.Reach ts ps js o x) : ps ⊆ js := by
  induction r with
  | init => unfold joins; cases p.joinRightFirst <;> simp
  | spawn _ ih | acquire _ _ _ ih => exact ih
  | release _ _ ih => exact List.Subset.trans (List.erase_subset ..) ih
  | join _ done ih =>
    intro a ha
    rcases List.mem_cons.mp (ih ha) with eq | mem
    · subst a; contradiction
    · exact mem

end Joined
end Aeneas.Concurrent
