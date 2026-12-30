module
public import Aeneas.Concurrent.Counter
public import Aeneas.Concurrent.Mutex
@[expose] public section

open Aeneas Aeneas.Std Aeneas.Concurrent counter

namespace Aeneas.Concurrent.Counter

structure Thread where
  live : Bool := false
  joined : Bool := false
  code : List Op := []
  snapshot : Option Nat := none
  writes : Nat := 0

structure State where
  todo : List Parent
  left : Thread := {}
  right : Thread := {}
  mutex : Mutex := {}
  value : Nat

def State.get (s : State) (id : Bool) := if id then s.right else s.left

def State.put (s : State) (id : Bool) (t : Thread) :=
  if id then { s with right := t } else { s with left := t }

def parentStep (body : List Op) (s : State) : Outcome State :=
  match s.todo with
  | [] => .blocked
  | .Spawn id :: rest =>
    let t := s.get id
    if t.live || t.joined then .fault
    else .move (State.put { s with todo := rest } id { live := true, code := body })
  | .Join id :: rest =>
    let t := s.get id
    if !t.live then .fault
    else if !t.code.isEmpty then .blocked
    else if s.mutex.owns id || t.snapshot.isSome then .fault
    else .move (State.put { s with todo := rest } id { t with live := false, joined := true })

/-- Reading and writing are separate scheduler steps even while the guard is held. -/
def workerStep (s : State) (id : Bool) : Outcome State :=
  let t := s.get id
  let mine := s.mutex.owns id
  if !t.live then .blocked else
  match t.code with
  | [] => .blocked
  | .Acquire :: rest =>
    if mine then .fault
    else if !s.mutex.available then .blocked
    else .move (State.put { s with mutex := s.mutex.transfer id true } id { t with code := rest })
  | .Read :: rest =>
    if !mine then .fault
    else .move (s.put id { t with code := rest, snapshot := some s.value })
  | .WriteNext :: rest =>
    if !mine then .fault else
    match t.snapshot with
    | none => .fault
    | some n => .move (State.put { s with value := n + 1 } id
        { t with code := rest, snapshot := none, writes := t.writes + 1 })
  | .Release :: rest =>
    if !mine then .fault
    else .move (State.put { s with mutex := s.mutex.transfer id false } id { t with code := rest })

def finished (s : State) := s.todo.isEmpty && s.left.joined && s.right.joined

def localOK (s : State) (id : Bool) :=
  let t := s.get id
  t.writes ≤ 1 && match t.snapshot with
    | none => true
    | some n => s.mutex.owns id && n == s.value && n < 2

def invariant (s : State) :=
  s.mutex.separated && localOK s false && localOK s true &&
  s.value == s.left.writes + s.right.writes &&
  (!finished s || (s.mutex.available && s.left.writes == 1 && s.right.writes == 1))

/-- None schedules the parent. The two child identifiers are false and true. -/
def machine (body : List Op) : Machine State (Option Bool) where
  actors := [none, some false, some true]
  step s a := match a with
    | none => parentStep body s
    | some id => workerStep s id
  invariant := invariant
  finished := finished

def start (p : List Parent) (n : Nat) : State := { todo := p, value := n }

/-- One step per instruction. Any remaining enabled step at depth twelve fails. -/
def certified (p : List Parent) (w : List Op) (n : Nat) :=
  (machine w).check 12 (start p n) = true

theorem extracted :
    parent ⦃ p => worker ⦃ w => initial ⦃ n => certified p.val w.val n.val ⦄ ⦄ ⦄ := by
  simp only [parent, worker, initial, WP.spec_ok, Array.make_val]
  unfold certified
  decide +kernel

theorem increment_spec (x : U64) (h : x.val < 2) :
    increment x ⦃ y => y.val = x.val + 1 ⦄ := by
  unfold increment
  step*

/-- Every reachable read is representable, and checked Rust addition realizes
the natural-number update in workerStep without overflow or panic. -/
def writeAgrees (s : State) (id : Bool) : Prop :=
  ∀ n, (s.get id).snapshot = some n →
    s.mutex.owns id = true ∧ n = s.value ∧
    ∃ x : U64, x.val = n ∧ increment x ⦃ y => y.val = n + 1 ⦄

theorem write_agrees {s : State} {id : Bool} (h : localOK s id = true) :
    writeAgrees s id := by
  intro n hn
  simp [localOK, hn] at h
  obtain ⟨_, hown, heq, hlt⟩ := h
  refine ⟨hown, heq, ?_⟩
  have small : n = 0 ∨ n = 1 := by grind
  rcases small with rfl | rfl
  · exact ⟨0#u64, rfl, increment_spec _ (by decide)⟩
  · exact ⟨1#u64, rfl, increment_spec _ (by decide)⟩

structure Safety (w : List Op) (s : State) : Prop where
  exclusive : ¬ (s.mutex.owns false = true ∧ s.mutex.owns true = true)
  accounting : s.value = s.left.writes + s.right.writes
  arithmetic : ∀ id, writeAgrees s id
  noFault : ∀ a ∈ (machine w).actors, (machine w).step s a ≠ .fault
  progress : finished s = true ∨ (machine w).enabled s = true
  result : finished s = true →
    s.value = 2 ∧ s.left.writes = 1 ∧ s.right.writes = 1 ∧ s.mutex.available = true

def Verified (p : List Parent) (w : List Op) (n : Nat) : Prop :=
  (∃ t, (machine w).Reach (start p n) t ∧ finished t = true) ∧
  ∀ s, (machine w).Reach (start p n) s → Safety w s

theorem verify {p w n} (h : certified p w n) : Verified p w n := by
  refine ⟨(machine w).completion h .init, ?_⟩
  intro s r
  obtain ⟨inv, progress, valid⟩ := (machine w).sound h r
  change invariant s = true at inv
  simp only [invariant, Bool.and_eq_true, beq_iff_eq] at inv
  obtain ⟨⟨⟨⟨sep, left⟩, right⟩, total⟩, post⟩ := inv
  refine ⟨s.mutex.exclusive sep, total, ?_, valid, progress, ?_⟩
  · intro id
    cases id
    · exact write_agrees left
    · exact write_agrees right
  · intro done
    simp [done] at post
    obtain ⟨free, l, r'⟩ := post
    exact ⟨by rw [total, l, r'], l, r', free⟩

/-- The instruction streams and starting value come from the Aeneas translation. -/
theorem two_thread_counter :
    parent ⦃ p => worker ⦃ w => initial ⦃ n => Verified p.val w.val n.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono extracted
  intro p hp
  apply WP.spec_mono hp
  intro w hw
  apply WP.spec_mono hw
  exact fun _ h => verify h

/-- Without acquisition the first read is invalid, even if scheduling is serial. -/
theorem missing_lock_rejected :
    (machine [.Read, .WriteNext, .Release]).check 12
      (start [.Spawn false, .Spawn true, .Join false, .Join true] 0) = false := by
  decide +kernel

end Aeneas.Concurrent.Counter
