module
public import Aeneas.Concurrent.Network
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Durable

/-- Durable acceptance immediately reserves the ticket. The physical
    transport may deliver it many times. Retries keep this reservation. -/
structure Tracks (disk : U32 → Row) (q : Pool U32) : Prop where
  reachable : Pool.Reach 1 q
  openPool : q.closed = false
  empty : q.queued = []
  neverAbandoned : q.abandoned = []
  uniqueIds : q.accepted.Nodup
  uniqueActive : q.active.Nodup
  uniqueResults : q.completed.Nodup
  accepted : ∀ id, id ∈ q.accepted ↔ (disk id).present = true
  pending : ∀ id, id ∈ q.active ↔ (disk id).present = true ∧ (disk id).done = false
  finished : ∀ id, id ∈ q.completed ↔ (disk id).present = true ∧ (disk id).done = true

def Corresponds (disk : U32 → Row) := ∃ q, Tracks disk q

theorem initial : Corresponds ({} : World).disk := by
  exact ⟨{},.init,rfl,rfl,rfl,.nil,.nil,.nil,by simp,by simp,by simp⟩

theorem preserve {disk : U32 → Row} (h : Corresponds disk) (i : U32)
    (r : Row) (delta : Delta (disk i) r) : Corresponds (write disk i r) := by
  obtain ⟨q,t⟩ := h
  have accepted := t.accepted
  have pending := t.pending
  have finished := t.finished
  generalize eq : disk i = old at delta
  cases delta with
  | same =>
    have unchanged : write disk i r = disk := by
      funext j
      by_cases e : j = i <;> simp [write,e,eq]
    rw [unchanged]; exact ⟨q,t⟩
  | newJob v fresh =>
    have unseen : i ∉ q.accepted := by simp [accepted,eq,fresh]
    have idle : i ∉ q.active := by simp [pending,eq,fresh]
    have sent := Pool.Reach.next t.reachable (.send _ i t.openPool (by simp [t.empty]))
    have taken := Pool.Reach.next sent (.take _ i [] (by simp [t.empty]))
    refine ⟨_,taken,t.openPool,rfl,t.neverAbandoned,?_,.cons idle t.uniqueActive,
      t.uniqueResults,?_,?_,?_⟩
    · exact List.nodup_append.mpr ⟨t.uniqueIds,by simp,by grind⟩
    · intro j
      by_cases e : j = i <;> simp [write,e,accepted]
    · intro j
      by_cases e : j = i <;> simp [write,e,pending]
    · intro j
      by_cases e : j = i <;> simp [write,e,finished,eq,fresh]
  | reassign token deadline _ _ _ =>
    refine ⟨q,{t with accepted := ?_,pending := ?_,finished := ?_}⟩
    · intro j
      by_cases e : j = i <;> simp [write,e,accepted,eq]
    · intro j
      by_cases e : j = i <;> simp [write,e,pending,eq]
    · intro j
      by_cases e : j = i <;> simp [write,e,finished,eq]
  | complete a b =>
    have active : i ∈ q.active := by simp [pending,eq,a,b]
    have fresh : i ∉ q.completed := by simp [finished,eq,b]
    obtain ⟨pre,post,split⟩ := List.mem_iff_append.mp active
    have before := t.uniqueActive
    rw [split] at before
    have after : (i :: (pre ++ post)).Nodup := List.perm_middle.nodup_iff.mp before
    have endStep := Pool.Reach.next t.reachable (.finish _ i pre post split)
    refine ⟨_,endStep,t.openPool,t.empty,t.neverAbandoned,t.uniqueIds,
      (List.nodup_cons.mp after).2,.cons fresh t.uniqueResults,?_,?_,?_⟩
    · intro j
      by_cases e : j = i <;> simp [write,e,accepted,eq]
    · intro j
      by_cases e : j = i
      · subst j
        exact iff_of_false (List.nodup_cons.mp after).1 (by simp [write])
      · have mem := pending j
        rw [split] at mem
        simpa [write,e] using mem
    · intro j
      by_cases e : j = i <;> simp [write,e,finished,a]

theorem simulation {s : World} (h : Corresponds s.disk) (a : Action) :
    Corresponds (step model s a).disk := by
  rcases one_key s a with eq | ⟨i,r,eq,d⟩
  · rw [eq]; exact h
  · rw [eq]; exact preserve h i r d

theorem channel (actions : List Action) :
    Corresponds (replay model {} actions).disk := by
  suffices ∀ s : World, Corresponds s.disk → Corresponds (replay model s actions).disk from
    this {} initial
  induction actions with
  | nil => exact fun _ h => h
  | cons a actions ih => exact fun _ h => ih _ (simulation h a)

end Aeneas.Concurrent.Durable
