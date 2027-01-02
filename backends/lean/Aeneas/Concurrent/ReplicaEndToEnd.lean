module
public import Aeneas.Concurrent.ReplicaProof
public import Aeneas.Concurrent.DurableEndToEnd
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Durable
namespace Aeneas.Concurrent.Replica

abbrev Entry := U32 × Command
abbrev Disk := U32 → Row

noncomputable def applyRust (d : Disk) (e : Entry) : Disk :=
  write d e.1 (rust e.2 (d e.1)).1

def applySpec (d : Disk) (e : Entry) : Disk :=
  write d e.1 (spec (d e.1) e.2).1

theorem replay_eq : applyRust = applySpec := by
  funext d e
  unfold applyRust applySpec
  rw [decision]

theorem tracks (xs : List Entry) {d : Disk} (h : Corresponds d) :
    Corresponds (xs.foldl applySpec d) := by
  induction xs generalizing d with
  | nil => exact h
  | cons e _ ih => exact ih (preserve h e.1 _ (spec_change _ _))

noncomputable def recover (xs : List Entry) := xs.foldl applyRust ({} : World).disk

variable {s t : State Entry} {a b : U64}

/-- At every chosen ballot the extracted log replay has exactly the model's
observable disk, with a witness in the original worker pool. -/
theorem verified (s : State Entry) (b : U64) (d : Disk) :
    (Reach impl s ∧ chosen impl s b ∧ recover (s.logs b) = d) ↔
    (Reach model s ∧ chosen model s b ∧
      (s.logs b).foldl applySpec ({} : World).disk = d ∧ Corresponds d) := by
  unfold recover
  rw [correspondence,replay_eq]
  constructor
  · rintro ⟨h,c,rfl⟩
    exact ⟨h,c,rfl,tracks _ initial⟩
  · exact fun ⟨h,c,e,_⟩ => ⟨h,c,e⟩

theorem stable (xs : List Entry) (d : Disk) (id : U32)
    (present : (d id).present = true) (done : (d id).done = true) :
    xs.foldl applySpec d id = d id := by
  induction xs generalizing d with
  | nil => rfl
  | cons e _ ih =>
    have eq : applySpec d e id = d id := by
      unfold applySpec write
      split
      · rename_i same
        subst id
        have h := spec_change (d e.1) e.2
        generalize d e.1 = before at h done present ⊢
        generalize (spec before e.2).1 = after at h ⊢
        cases h <;> grind
      · rfl
    exact (ih _ (by rw [eq,present]) (by rw [eq,done])).trans eq

theorem failover (h : Reach impl s) (ca : chosen impl s a)
    (cb : chosen impl s b) (e : a ≤ b) (id : U32)
    (present : (recover (s.logs a) id).present = true)
    (done : (recover (s.logs a) id).done = true) :
    recover (s.logs b) id = recover (s.logs a) id := by
  rw [correspondence] at h ca cb
  obtain ⟨ys,eq⟩ := prefix_commit h ca cb e
  rw [← eq]
  unfold recover at *
  rw [replay_eq] at present done ⊢
  rw [List.foldl_append]
  exact stable _ _ _ present done


/-- Concrete evidence at the coordinator boundary. The environment chooses
delivery and crash points. A peer's reply must come from its durable state.
Only the owner starts a proposal, with at most one new command. -/
inductive Event : State Entry → State Entry → Prop where
  | promiseAck {s n b} : impl.allow true b (s.high n) (s.last n) →
      Event s (promise s n b)
  | leader {s : State Entry} {b : U64} {rest : List Reply} (cmd : Option Entry)
      (first : Reply) (self : first.1 = owner b)
      (valid : ∀ x ∈ first :: rest, Receipt s x.1 b x.2)
      (enough : impl.majority (fun n => ∃ j, (n,j) ∈ first :: rest))
      (yes : impl.allow false b (s.high (owner b)) (s.last (owner b))) :
      Event s (propose s b (rest.foldl (selectLog impl) first).2 cmd.toList)
  | follower {s n b} : issued s b → impl.allow false b (s.high n) (s.last n) →
      Event s (recordVote s n b s.logs)
  | pause {s : State Entry} : Event s s

theorem simulate (e : Event s t) : Step impl s t := by
  cases e with
  | promiseAck yes => exact .prepare yes
  | leader _ first _ valid enough yes => exact .issue yes (campaign first _ valid enough)
  | follower sent yes => exact .accept yes sent
  | pause => exact .idle

inductive Trace (s : State Entry) : State Entry → Prop where
  | start : Trace s s
  | next {u v} : Trace s u → Event u v → Trace s v

theorem trace_reach (h : Reach impl s) (run : Trace s t) : Reach impl t := by
  induction run with
  | start => exact h
  | next _ ev ih => exact .next ih (simulate ev)

theorem publish (run : Trace {} s) (acks : List Node) (valid : ∀ n ∈ acks, s.voted n b)
    (enough : impl.majority (fun n => n ∈ acks)) :
    Reach model s ∧ chosen model s b ∧
    (s.logs b).foldl applySpec ({} : World).disk = recover (s.logs b) ∧
    Corresponds (recover (s.logs b)) := by
  have c := acknowledged acks valid enough
  exact (verified _ _ _).mp ⟨trace_reach .init run,by rw [correspondence]; exact c,rfl⟩

theorem across_restarts (run : Trace {} s) (later : Trace s t)
    (ca : chosen impl s a) (cb : chosen impl t b) (le : a ≤ b) :
    s.logs a <+: t.logs b := by
  have h := trace_reach .init run
  have saved : chosen model t a ∧ t.logs a = s.logs a := by
    clear cb
    induction later with
    | start => rw [correspondence] at ca; exact ⟨ca,rfl⟩
    | next prev ev ih =>
      have r := trace_reach h prev
      have step := simulate ev
      rw [correspondence] at r step
      obtain ⟨c,eq⟩ := retained r step ih.1
      exact ⟨c,eq.trans ih.2⟩
  have r := trace_reach h later
  rw [correspondence] at r cb
  rw [← saved.2]
  exact prefix_commit r saved.1 cb le

end Aeneas.Concurrent.Replica
