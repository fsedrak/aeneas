module
public import Aeneas.Concurrent.AdapterProof
public import Aeneas.Concurrent.Retry
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Durable
namespace Aeneas.Concurrent.Replica.Client.Retry
open Driver
open scoped Classical

def reply (key : U32) (r : Row) :=
  if r.present then retry.Reply.Found key r.value r.generation r.done else retry.Reply.Absent

def view (key : U32) (cmd : Option U32) (r : Row) :=
  if r.present then
    if cmd.isSome then retry.Output.Stored key r.value
    else retry.Output.Row key r.value r.generation r.done
  else retry.Output.Absent

theorem observe (key : U32) (cmd : Option U32) (r : Row)
    (valid : cmd.isSome → r.present) :
    retry.observe key cmd (reply key r) = .ok (some (view key cmd r)) := by
  cases cmd <;> cases h : r.present <;> simp [reply,view,h,retry.observe,
    core.option.Option.is_some,core.option.Option.is_none] at *

theorem wrong_key (x y v t : U32) (d : Bool) (cmd : Option U32) (ne : y ≠ x) :
    retry.observe x cmd (.Found y v t d) = .ok none := by
  simp [retry.observe,ne]

theorem no_absent_write (x v : U32) : retry.observe x (some v) .Absent = .ok none := by rfl

def index : Node → U8
  | .a => 0#u8 | .b => 1#u8 | .c => 2#u8

def next : Node → Node
  | .a => .b | .b => .c | .c => .a

def target : Nat → Node
  | 0 => .a
  | n+1 => next (target n)

theorem rotate (i : Node) : retry.rotate (index i) = .ok (index (next i)) := by
  cases i <;> rfl

theorem fair (n : Nat) (i : Node) : ∃ k, n ≤ k ∧ k ≤ n+2 ∧ target k = i := by
  have hit : target n = i ∨ next (target n) = i ∨ next (next (target n)) = i := by
    cases target n <;> cases i <;> decide
  rcases hit with h|h|h
  · exact ⟨n,le_rfl,by grind,h⟩
  · exact ⟨n+1,by grind,by grind,h⟩
  · exact ⟨n+2,by grind,le_rfl,h⟩

variable {T : Type} {net : retry.Exchange T} {key : U32} {cmd : Option U32}

/-- Finite failed prefix followed by a returned observation. -/
inductive Attempts (net : retry.Exchange T) (key : U32) (cmd : Option U32) :
    Nat → T → Nat → retry.Output → T → Prop where
  | stop {n s t r v} (io : net.attempt s (index (target n)) key cmd = .ok (r,t))
      (ok : retry.observe key cmd r = .ok (some v)) : Attempts net key cmd n s n v t
  | again {n s m t u r v} (io : net.attempt s (index (target n)) key cmd = .ok (r,t))
      (miss : retry.observe key cmd r = .ok none)
      (tail : Attempts net key cmd (n+1) t m v u) : Attempts net key cmd n s m v u

theorem extracted {n m s t v} (h : Attempts net key cmd n s m v t) :
    retry.run_loop net s key cmd (index (target n)) = .ok (v,t) := by
  induction h with
  | stop io ok =>
    unfold retry.run_loop
    rw [loop]
    simp [retry.run_loop.body,io,ok]
  | again io miss _ ih =>
    rw [← ih]
    unfold retry.run_loop
    rw [loop]
    simp [retry.run_loop.body,io,miss,rotate,target]

/-- An opportunity can fail before reaching the server, while soliciting
votes, or after commit but before the client receives a complete reply. -/
structure Trial where
  server : Node
  serving : Bool
  connected : Bool
  intact : Bool
  capacity : Bool
  state : State Unit
  ballot : U64
  live : Node → Prop
  row : Row

def ready (a : Trial) (n : Nat) (cmd : Option U32) : Prop :=
  target n = a.server ∧ a.connected ∧ a.intact ∧ a.capacity ∧
  let installed := decide (Effect.install ∈ (votePath a.state a.live a.ballot).1)
  Effect.answer_client ∈ (client a.serving cmd.isSome installed installed).1

theorem ready_iff (a : Trial) (n : Nat) (cmd : Option U32) :
    ready a n cmd ↔ target n = a.server ∧ a.connected ∧ a.intact ∧ a.capacity ∧
      a.serving ∧ Effect.install ∈ (votePath a.state a.live a.ballot).1 := by
  simp [ready,reply_gate]

/-- Actual parser outcomes that cannot complete a logical operation. -/
inductive Miss (key : U32) (cmd : Option U32) : retry.Reply → Prop where
  | lost : Miss key cmd .Pending
  | wrong {id v t d} : id ≠ key → Miss key cmd (.Found id v t d)
  | absent : cmd.isSome → Miss key cmd .Absent

theorem miss_none {r : retry.Reply} (bad : Miss key cmd r) :
    retry.observe key cmd r = .ok none := by
  cases bad with
  | lost => rfl
  | wrong ne => exact wrong_key _ _ _ _ _ _ ne
  | absent someValue => cases cmd <;> first | rfl | contradiction

/-- Constrain only attempts that actually run. Later schedule slots
are counterfactual opportunities and need no I/O witnesses. -/
structure Script (net : retry.Exchange T) (key : U32) (cmd : Option U32) where
  state : Nat → T
  trial : Nat → Trial
  io : ∀ n, (∀ j, j < n → ¬ready (trial j) j cmd) →
    ∃ r, net.attempt (state n) (index (target n)) key cmd = .ok (r,state (n+1)) ∧
      (ready (trial n) n cmd → r = reply key (trial n).row ∧ (cmd.isSome → (trial n).row.present)) ∧
      (¬ready (trial n) n cmd → Miss key cmd r)

variable (s : Script net key cmd)

theorem first (k : Nat) (hit : ready (s.trial k) k cmd)
    (miss : ∀ j, j < k → ¬ ready (s.trial j) j cmd) :
    Attempts net key cmd 0 (s.state 0) k (view key cmd (s.trial k).row) (s.state (k+1)) := by
  suffices ∀ n, n ≤ k →
      Attempts net key cmd n (s.state n) k (view key cmd (s.trial k).row) (s.state (k+1)) from
    this 0 (Nat.zero_le _)
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    obtain ⟨r,io,yes,_⟩ := s.io k miss
    obtain ⟨eq,valid⟩ := yes hit
    apply Attempts.stop io
    rw [eq]
    exact observe _ _ _ valid
  | of_succ n lt ih =>
    obtain ⟨r,io,_,no⟩ := s.io n (fun j hj => miss j (lt_trans hj lt))
    exact Attempts.again io (miss_none (no (miss n lt))) ih

/-- A quiet window lasts one rotation after election. All earlier attempts
may drop, time out, lose the reply, or crash at any persistence boundary. -/
structure Window (trial : Nat → Trial) (elected : Nat) (leader : Node) : Prop where
  reachable : ∀ n, elected ≤ n → n ≤ elected+2 → target n = leader →
    let a := trial n
    a.server = leader ∧ a.connected ∧ a.intact ∧ a.capacity ∧ a.serving ∧
    Bounds a.state ∧ majority a.live ∧ a.live (owner a.ballot) ∧
    (∀ i, a.live i → a.state.high i < a.ballot)

theorem window_hit {n leader} (w : Window s.trial n leader) :
    ∃ k, n ≤ k ∧ k ≤ n+2 ∧ ready (s.trial k) k cmd := by
  obtain ⟨k,lo,hi,h⟩ := fair n leader
  obtain ⟨srv,c,d,f,l,bd,q,mine,fresh⟩ := w.reachable k lo hi h
  exact ⟨k,lo,hi,(ready_iff ..).mpr
    ⟨h.trans srv.symm,c,d,f,l,wins bd q mine fresh⟩⟩

theorem progress {polls : Nat → Sample} {start timeout live}
    (elect : Stable polls start timeout live)
    (window : ∀ n, start ≤ n → (polls n).leader → ∃ leader, Window s.trial n leader) :
    ∃ n k, start ≤ n ∧ (polls n).leader ∧ k ≤ n+2 ∧ ready (s.trial k) k cmd ∧
      (∀ j, j < k → ¬ ready (s.trial j) j cmd) ∧
      retry.run net (s.state 0) key cmd = .ok (view key cmd (s.trial k).row,s.state (k+1)) := by
  obtain ⟨n,lo,leader⟩ := eventual_election elect
  obtain ⟨i,w⟩ := window n lo leader
  obtain ⟨j,_,hi,h⟩ := window_hit s w
  have existsHit : ∃ k, ready (s.trial k) k cmd := ⟨j,h⟩
  let k := Nat.find existsHit
  have ok := Nat.find_spec existsHit
  have before : ∀ a, a < k → ¬ready (s.trial a) a cmd := fun _ => Nat.find_min existsHit
  exact ⟨n,k,lo,leader,le_trans (Nat.find_min' existsHit h) hi,ok,before,extracted (first s k ok before)⟩

theorem minority (a : Trial) (n : Nat) (cmd : Option U32) (no : ¬majority a.live) :
    ¬ready a n cmd := by
  rw [ready_iff]
  rintro ⟨_,_,_,_,_,h⟩
  unfold votePath at h
  rw [install_gate] at h
  have q := of_decide_eq_true h.1
  rw [correspondence] at q
  simp only [model] at q
  exact no (mono q (fun _ hi => hi.1))

end Aeneas.Concurrent.Replica.Client.Retry
