module
public import Aeneas.Concurrent.Channel
public import Aeneas.Concurrent.CoreQueue
@[expose] public section
open Aeneas.Std core_queue
namespace Aeneas.Concurrent.QueueProof
variable {α : Type}

def contents : Queue α → List α
  | .Empty => []
  | .One x => [x]
  | .Two x y => [x,y]

/-- The sender keeps the rejected ticket. Successful sends append exactly once. -/
theorem enqueue (q : Queue α) (closed : Bool) (x : α) {q' rejected}
    (h : send q closed x = .ok (q',rejected)) :
    (closed = false ∧ (contents q).length < 2 ∧ rejected = none ∧
      contents q' = contents q ++ [x]) ∨
    ((closed = true ∨ (contents q).length = 2) ∧ rejected = some x ∧ q' = q) := by
  cases q <;> cases closed <;> simp [send, contents] at h ⊢ <;> grind [contents]

theorem fifo (q : Queue α) {q' x}
    (h : take q none = .ok (q',some x)) : contents q = x :: contents q' := by
  cases q <;> simp [take] at h <;> grind [contents]

theorem occupied (q : Queue α) (x : α) : take q (some x) = .ok (q,some x) := rfl

/-- Interleave any number of receivers. A worker owns the occurrence removed
from the front until it returns that exact occurrence to finish. -/
inductive Run : Pool α → List α → Prop where
  | init : Run {} []
  | sendOk {s mail} (q q' : Queue α) (x) : Run s mail → s.queued = contents q →
      send q s.closed x = .ok (q',none) →
      Run {s with queued := contents q', accepted := s.accepted ++ [x]} mail
  | refused {s mail} (q q' : Queue α) (x y) : Run s mail → s.queued = contents q →
      send q s.closed x = .ok (q',some y) → Run {s with queued := contents q'} mail
  | start {s mail} (q q' : Queue α) (x) : Run s mail → s.queued = contents q →
      take q none = .ok (q',some x) →
      Run {s with queued := contents q', active := x :: s.active} mail
  | complete {s mail} (x y pre post cancel lost reply) : Run s mail →
      s.active = pre ++ x :: post → finish (some x) cancel = .ok (some y,none) →
      deliver (some y) lost = .ok reply →
      Run {s with active := pre ++ post, completed := y :: s.completed} (reply.toList ++ mail)
  | cancel {s mail} (x y pre post flag) : Run s mail →
      s.active = pre ++ x :: post → finish (some x) flag = .ok (none,some y) →
      Run {s with active := pre ++ post, abandoned := y :: s.abandoned} mail
  | close {s mail} : Run s mail → Run {s with closed := true} mail
  | disconnect {s mail} (q q' rest : Queue α) : Run s mail → s.queued = contents q →
      core_queue.disconnect q = .ok (q',rest) →
      Run {s with queued := contents q', abandoned := contents rest ++ s.abandoned, closed := true} mail

theorem refinement {s : Pool α} {mail} (h : Run s mail) :
    Pool.Reach 2 s ∧ mail.Sublist s.completed := by
  induction h with
  | init => exact ⟨.init, List.Sublist.refl _⟩
  | sendOk q q' x _ eq sent ih =>
    obtain ⟨cl,space,_,app⟩ := (enqueue q _ x sent).resolve_right (by simp)
    rw [app, ← eq]
    exact ⟨.next ih.1 (.send _ _ cl (eq.symm ▸ space)), ih.2⟩
  | refused q q' x y _ eq sent ih =>
    obtain ⟨_,_,rfl⟩ := (enqueue q _ x sent).resolve_left (by simp)
    rw [← eq]
    exact ih
  | start q q' x _ eq taken ih =>
    exact ⟨.next ih.1 (.take _ _ _ (eq.trans (fifo q taken))), ih.2⟩
  | complete x y pre post cancel lost reply _ active res out ih =>
    have same : x = y := by cases cancel <;> simp [finish] at res; grind
    subst y
    refine ⟨.next ih.1 (.finish _ _ _ _ active), ?_⟩
    cases lost <;> simp [deliver] at out <;> subst reply
    · exact .cons_cons _ ih.2
    · exact .cons _ ih.2
  | cancel x y pre post flag _ active res ih =>
    have same : x = y := by cases flag <;> simp [finish] at res; grind
    subst y
    exact ⟨.next ih.1 (.cancel _ _ _ _ active), ih.2⟩
  | close _ ih => exact ⟨.next ih.1 (.close _), ih.2⟩
  | disconnect q q' rest _ eq res ih =>
    simp [core_queue.disconnect] at res
    obtain ⟨rfl,rfl⟩ := res
    rw [← eq]
    exact ⟨.next ih.1 (.disconnect _), ih.2⟩

theorem authentic [DecidableEq α] {s : Pool α} {mail} (run : Run s mail) {x} (h : x ∈ mail) :
    x ∈ s.accepted := Pool.no_invented_reply (refinement run).1 ((refinement run).2.subset h)

theorem multiplicity [DecidableEq α] {s : Pool α} {mail} (run : Run s mail) (x : α) :
    mail.count x ≤ s.accepted.count x := by
  obtain ⟨reach, sub⟩ := refinement run
  have count := List.Sublist.count_le x sub
  rw [Pool.conserved reach]
  simp only [Pool.tickets, List.count_append]
  grind

theorem no_duplicate [DecidableEq α] {s : Pool α} {mail} (run : Run s mail)
    (unique : s.accepted.Nodup) : mail.Nodup := by
  rw [List.nodup_iff_count_le_one] at unique ⊢
  exact fun x => Nat.le_trans (multiplicity run x) (unique x)

/-- Concrete two-receiver execution. Both have dequeued before either finishes. -/
theorem example_run (a b : α) :
    ∃ s : Pool α, Run s [b] ∧ s.accepted = [a,b] ∧ s.abandoned = [a] ∧ s.closed = true := by
  have first := Run.sendOk .Empty (.One a) a .init rfl rfl
  have second := Run.sendOk (.One a) (.Two a b) b first rfl rfl
  have busy := Run.refused (.Two a b) (.Two a b) a a second rfl rfl
  have closed := Run.close busy
  have one := Run.start (.Two a b) (.One b) a closed rfl rfl
  have two := Run.start (.One b) .Empty b one rfl rfl
  have cancel := Run.cancel a a [b] [] true two rfl rfl
  have done := Run.complete b b [] [] false false (some b) cancel rfl rfl rfl
  exact ⟨_, done, rfl, rfl, rfl⟩

end Aeneas.Concurrent.QueueProof

namespace Aeneas.Concurrent.QueueProof
variable {α : Type}

/-- At the mutex boundary, removed jobs form a prefix of acceptance order.
This allows completions and delivery in a different order. -/
theorem fifo_history {capacity} {s : Pool α} (run : Pool.Reach capacity s) :
    ∃ removed, s.accepted = removed ++ s.queued := by
  induction run with
  | init => exact ⟨[],rfl⟩
  | next _ step ih =>
    obtain ⟨removed, eq⟩ := ih
    cases step with
    | send x _ _ => exact ⟨removed, by simp [eq]⟩
    | take x rest head =>
      exact ⟨removed ++ [x], by simp [eq, head]⟩
    | disconnect => exact ⟨_, (List.append_nil _).symm⟩
    | _ => exact ⟨removed,eq⟩

theorem lost_after_completion (a : α) :
    ∃ s : Pool α, Run s [] ∧ s.completed = [a] ∧ s.abandoned = [] := by
  have sent := Run.sendOk .Empty (.One a) a .init rfl rfl
  have active := Run.start (.One a) .Empty a sent rfl rfl
  exact ⟨_, Run.complete a a [] [] false true none active rfl rfl rfl, rfl,rfl⟩

theorem sender_lost (a : α) :
    ∃ s : Pool α, Run s [] ∧ s.abandoned = [a] ∧ s.closed = true ∧ s.queued = [] := by
  have sent := Run.sendOk .Empty (.One a) a .init rfl rfl
  exact ⟨_, Run.disconnect (.One a) .Empty (.One a) sent rfl rfl, rfl,rfl,rfl⟩

end Aeneas.Concurrent.QueueProof
