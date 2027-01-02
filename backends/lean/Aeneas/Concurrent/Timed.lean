module
public import Aeneas.Concurrent.Linearizable
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica.Client

/-- Drop the ghost ballot IDs and omit reads and recovery barriers.
No job command is emitted for a read. -/
def diskView (req : U64 → Request) (s : Ledger) : State Entry where
  high := s.high
  last := s.last
  voted := s.voted
  logs b := erase req (s.logs b)

theorem erasure {s : Ledger} {called : U64 → Prop} (req : U64 → Request)
    (r : Run called s) : Reach impl (diskView req s) := by
  induction r with
  | init => exact .init
  | prepare _ e ih => exact .next ih (.prepare e)
  | accept _ e v ih => exact .next ih (.accept e v)
  | @send u b k _ _ e cert ih =>
    have eq : diskView req (propose u b k [b]) =
        propose (diskView req u) b k (erase req [b]) := by
      unfold propose recordVote diskView
      congr 1
      funext j
      by_cases e : j = b <;> simp [erase,e,List.filterMap_append]
    rw [eq]
    exact .next ih (.issue e cert)

/-- The timestamp index orders invocation, voter and response events.
ACKs are counted by identity and can arrive after other voter steps.
A failed attempt is pending even if the client already received a transport error. -/
structure Schedule (h : History) (state : Nat → Ledger) (last : Nat) where
  initial : state 0 = {}
  step : ∀ n, n < last → Step impl (state n) (state (n+1))
  tags : Run h.invoked (state last)
  distinct : h.completed.Nodup
  prepare : ∀ b, (∃ c, issued (state last) c ∧ b ∈ (state last).logs c) →
    impl.majority (fun i => ∃ t, h.start b ≤ t ∧ t < last ∧
      impl.allow true b ((state t).high i) ((state t).last i) ∧
      state (t+1) = promise (state t) i b)
  replies : U64 → List Node
  durable : ∀ b i, i ∈ replies b → (state (h.finish b)).voted i b
  finished : ∀ b ∈ h.completed, h.finish b ≤ last
  gate : ∀ b ∈ h.completed, ∃ leader : Bool,
    let ok := @decide (impl.majority (fun i => i ∈ replies b)) (Classical.propDecidable _)
    Effect.answer_client ∈ (Driver.client leader (h.request b).cmd.isSome ok ok).1
  readback : ∀ b ∈ h.completed,
    h.answer b = recover ((diskView h.request (state (h.finish b))).logs b) (h.request b).key

variable {h : History} {state : Nat → Ledger} {last : Nat}

theorem at_time (sc : Schedule h state last) (t : Nat) (le : t ≤ last) :
    Reach model (state t) := by
  rw [← correspondence]
  induction t with
  | zero => rw [sc.initial]; exact .init
  | succ n ih => exact .next (ih (by grind)) (sc.step _ le)

theorem keep_vote (sc : Schedule h state last) {n m : Nat} {i : Node} {a : U64}
    (vote : (state n).voted i a) (lo : n ≤ m) (hi : m ≤ last) : (state m).voted i a := by
  induction m,lo using Nat.le_induction with
  | base => exact vote
  | succ j _ ih =>
    have v := ih (by grind)
    have keep {s u : Ledger} (st : Step impl s u) (x : s.voted i a) : u.voted i a := by
      cases st with
      | idle | prepare _ => exact x
      | accept _ _ | issue _ _ => exact Or.inl x
    exact keep (sc.step _ hi) v

theorem keep_result (sc : Schedule h state last) {n m : Nat} {a : U64}
    (c : chosen model (state n) a) (lo : n ≤ m) (hi : m ≤ last) :
    chosen model (state m) a ∧ (state m).logs a = (state n).logs a := by
  induction m,lo using Nat.le_induction with
  | base => exact ⟨c,rfl⟩
  | succ j _ ih =>
    obtain ⟨prev,eq⟩ := ih (by grind)
    have st := sc.step j hi
    rw [correspondence] at st
    obtain ⟨next,d⟩ := retained (at_time sc j (by grind)) st prev
    exact ⟨next,d.trans eq⟩

theorem client_linearizability (sc : Schedule h state last) : Linearizable h := by
  classical
  apply linearizable (s := state last)
  refine ⟨sc.tags, sc.distinct, fun b i => b ∈ h.completed ∧ i ∈ sc.replies b,
    ?_, ?_, ?_⟩
  · rintro b i ⟨done,v⟩
    exact keep_vote sc (sc.durable _ _ v) (sc.finished b done) le_rfl
  · intro b member
    have prep := sc.prepare b member
    rw [correspondence] at prep ⊢
    simp only [model] at prep ⊢
    apply mono prep
    rintro i ⟨t,after,lt,yes,_⟩
    refine ⟨state t,at_time sc t lt.le,yes,?_⟩
    rintro a _ before ⟨_,v⟩
    exact keep_vote sc (sc.durable _ _ v) (le_trans before.le after) lt.le
  · intro b m
    obtain ⟨leader,gate⟩ := sc.gate b m
    dsimp only at gate
    have ok := (Driver.reply_gate _ _ _ _).mp gate
    simp only [ite_self] at ok
    have maj := of_decide_eq_true ok.2
    have c := acknowledged _ (sc.durable b) maj
    have eq := (keep_result sc c (sc.finished b m) le_rfl).2
    refine ⟨leader,true,true,?_,fun _ => ⟨?_,?_⟩⟩
    · rw [Driver.reply_gate]
      exact ⟨ok.1,by simp⟩
    · rw [correspondence] at maj ⊢
      simp only [model] at maj ⊢
      exact mono maj (fun _ v => ⟨m,v⟩)
    · rw [eq]
      exact sc.readback b m

end Aeneas.Concurrent.Replica.Client
