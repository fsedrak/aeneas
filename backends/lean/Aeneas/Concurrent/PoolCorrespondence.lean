module
public import Aeneas.Concurrent.PoolProgram
@[expose] public section
open Aeneas.Std Aeneas.Concurrent Aeneas.Concurrent.Orchestration
namespace extracted_pool

def cancelled : Reply := (none, some 41)
def completed : Reply := (some 42, none)
def expected (leftFirst : Bool) : Report :=
  ⟨[none,none,some 43,some 44],
   if leftFirst then [cancelled,completed] else [completed,cancelled],
   none, none, [55], (none,none)⟩

/-- Compute every output using the functions re-extracted with the launcher. -/
theorem evaluate (leftFirst : Bool) :
    execute program leftFirst = .ok (expected leftFirst) := by
  have decoded : decode program = some ⟨41,42,43,44,41,false⟩ := by rfl
  unfold execute
  rw [decoded]
  cases leftFirst <;> simp [run, work, core_queue.send, core_queue.take, core_queue.finish,
    core_queue.deliver, core_queue.disconnect, unwrapJob, program, expected,
    cancelled, completed, QueueProof.contents]

def finalState : Pool Nat :=
  {accepted := [41,42], completed := [42], abandoned := [41], closed := true}

def disconnected : Pool Nat :=
  {accepted := [55], abandoned := [55], closed := true}

/-- Both completion orders give the same abstract state, including the
abandoned ticket and the exact message list. Neither requires waiting
for the first spawned thread to finish before the second one. -/
theorem linearizes (cancelFirst : Bool) :
    QueueProof.Run finalState [42] ∧ QueueProof.Run disconnected [] := by
  open Aeneas.Concurrent.QueueProof in
    have a := Run.sendOk .Empty (.One 41) 41 .init rfl rfl
    have b := Run.sendOk (.One 41) (.Two 41 42) 42 a rfl rfl
    have full := Run.refused (.Two 41 42) (.Two 41 42) 43 43 b rfl rfl
    have close := Run.close full
    have shut := Run.refused (.Two 41 42) (.Two 41 42) 44 44 close rfl rfl
    have x := Run.start (.Two 41 42) (.One 42) 41 shut rfl rfl
    have y := Run.start (.One 42) .Empty 42 x rfl rfl
    constructor
    · cases cancelFirst
      · have finished := Run.complete 42 42 [] [41] false false (some 42) y rfl rfl rfl
        exact Run.cancel 41 41 [] [] true finished rfl rfl
      · have stopped := Run.cancel 41 41 [42] [] true y rfl rfl
        exact Run.complete 42 42 [] [] false false (some 42) stopped rfl rfl rfl
    · have sent := Run.sendOk .Empty (.One 55) 55 .init rfl rfl
      exact Run.disconnect (.One 55) .Empty (.One 55) sent rfl rfl

/-- Observable refinement. The parent observes replies in handle order,
whereas the queue records completions in publication order. -/
def Model (s : Schedule) (r : Report) : Prop :=
  s.legal ∧ r = expected (decide (s.left.dequeue < s.right.dequeue)) ∧
  Pool.Reach 2 finalState ∧ Pool.Reach 2 disconnected ∧
  r.replies.filterMap Prod.fst = finalState.completed ∧
  r.replies.filterMap Prod.snd = finalState.abandoned ∧
  r.abandoned = disconnected.abandoned

theorem correspondence (s : Schedule) (fault : Option Failure) (r : Report) :
    Returns program s fault r ↔ fault = none ∧ Model s r := by
  unfold Returns Model
  constructor
  · rintro ⟨legal,clear,h⟩
    simp only [evaluate, (serialization legal).1] at h
    cases Result.ok_injective h
    -- Ticket 41 belongs to the first thread to dequeue, regardless of ID.
    let cancelFirst := if s.left.dequeue < s.right.dequeue then
      decide (s.left.finish < s.right.finish) else decide (s.right.finish < s.left.finish)
    obtain ⟨main,other⟩ := linearizes cancelFirst
    refine ⟨clear,legal,rfl,(QueueProof.refinement main).1,(QueueProof.refinement other).1,?_⟩
    cases decide (s.left.dequeue < s.right.dequeue) <;> exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨clear,legal,rfl,_⟩
    exact ⟨legal,clear,by simp only [evaluate,(serialization legal).1]⟩

def earlyLeft : Schedule :=
  ⟨⟨0,1,2,3,4,12,13⟩,⟨5,6,7,8,9,10,14⟩,15,16,17,18,19,20⟩

def earlyRight : Schedule :=
  ⟨⟨0,6,7,8,9,10,11⟩,⟨1,2,3,4,5,12,13⟩,14,15,16,17,18,19⟩

theorem left_witness : Returns program earlyLeft none (expected true) :=
  ⟨by decide, rfl, evaluate true⟩
theorem right_witness : Returns program earlyRight none (expected false) :=
  ⟨by decide, rfl, evaluate false⟩

/-- Exact set of possible normal observations, with no bound on time. -/
theorem outcomes (r : Report) : (∃ s, Returns program s none r) ↔
    r = expected true ∨ r = expected false := by
  constructor
  · rintro ⟨s,h⟩
    have eq := ((correspondence ..).mp h).2.2.1
    rw [eq]
    cases decide (s.left.dequeue < s.right.dequeue) <;> simp
  · rintro (rfl | rfl)
    · exact ⟨_, left_witness⟩
    · exact ⟨_, right_witness⟩

end extracted_pool
