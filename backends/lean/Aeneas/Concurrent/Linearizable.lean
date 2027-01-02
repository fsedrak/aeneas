module
public import Aeneas.Concurrent.Driver
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Durable
namespace Aeneas.Concurrent.Replica.Client

/-- Ballots tag individual invocations, including retries of the same job.
Reads and recovery rounds append a ghost tag only. -/
structure Request where
  key : U32
  cmd : Option Command

def erase (req : U64 → Request) (xs : List U64) :=
  xs.filterMap (fun b => (req b).cmd.map (fun c => ((req b).key,c)))

abbrev Ledger := State U64

/-- Refine the proposal step with one ghost tag per invocation. -/
inductive Run (called : U64 → Prop) : Ledger → Prop where
  | init : Run called {}
  | prepare {s i b} : Run called s → impl.allow true b (s.high i) (s.last i) →
      Run called (promise s i b)
  | send {s b k} : Run called s → called b →
      impl.allow false b (s.high (owner b)) (s.last (owner b)) →
      Election impl s b k → Run called (propose s b k [b])
  | accept {s i b} : Run called s → impl.allow false b (s.high i) (s.last i) →
      issued s b → Run called (recordVote s i b s.logs)

variable {s : Ledger} {called : U64 → Prop} {a b : U64}

theorem reach (h : Run called s) : Reach model s := by
  rw [← correspondence]
  induction h with
  | init => exact .init
  | prepare _ e ih => exact .next ih (.prepare e)
  | send _ _ e q ih => exact .next ih (.issue e q)
  | accept _ e v ih => exact .next ih (.accept e v)

def Ordered (xs : List U64) := xs.Pairwise (· < ·)
def Good (called : U64 → Prop) (s : Ledger) :=
  s.logs 0#u64 = [] ∧ ∀ b, issued s b →
    (∃ pre, s.logs b = pre ++ [b]) ∧ Ordered (s.logs b) ∧
    ∀ x ∈ s.logs b, called x ∧ x ≤ b

theorem good (h : Run called s) : Good called s := by
  induction h with
  | init => exact ⟨rfl,fun _ v => False.elim v⟩
  | prepare _ _ ih => exact ih
  | @accept u n y _ _ sent ih =>
    refine ⟨ih.1,fun x v => ih.2 x ?_⟩
    rcases v with v | ⟨_,rfl⟩
    · exact v
    · exact sent
  | @send u y k prev call e cert ih =>
    rw [correspondence] at e cert
    have bd := bounds (reach prev)
    have new := fresh bd e
    obtain ⟨⟨n,_,lt,seen,_⟩,_⟩ := cert
    have lower : Ordered (u.logs k) ∧ ∀ x ∈ u.logs k, called x ∧ x ≤ k := by
      rcases seen with rfl | vote
      · simp [ih.1,Ordered]
      · exact (ih.2 _ (bd.origin _ _ vote)).2
    have pos : 0#u64 < y := by simp at lt ⊢; grind
    constructor
    · simp only [propose,recordVote,pos.ne,ite_false,ih.1]
    intro x v
    rcases v with v | ⟨_,rfl⟩
    · have ne : x ≠ y := by intro eq; subst x; exact new v
      simpa only [propose,recordVote,ne,ite_false] using ih.2 x v
    · simp only [propose,recordVote,ite_true]
      refine ⟨⟨_,rfl⟩,?_,?_⟩
      · rw [Ordered,List.pairwise_append]
        refine ⟨lower.1,by simp,?_⟩
        intro j hj i hi
        obtain rfl := List.mem_singleton.mp hi
        exact lt_of_le_of_lt (lower.2 j hj).2 lt
      · intro j hj
        rcases List.mem_append.mp hj with m | m
        · exact ⟨(lower.2 _ m).1,le_trans (lower.2 _ m).2 lt.le⟩
        · obtain rfl := List.mem_singleton.mp m
          exact ⟨call,le_rfl⟩

/-- A finite response history. Pending operations can be completed or
omitted. The wire projection omits the expiry field of a row. -/
structure History where
  request : U64 → Request
  invoked : U64 → Prop
  completed : List U64
  start : U64 → Nat
  finish : U64 → Nat
  answer : U64 → Row

def sequential (h : History) (xs : List U64) (b : U64) :=
  (erase h.request xs).foldl applySpec ({} : World).disk (h.request b).key

/-- A legal sequential completion, with no duplicate invocations and
no reversal of any non-overlapping calls. -/
def Linearizable (h : History) :=
  ∃ xs : List U64, xs.Nodup ∧ (∀ x ∈ xs, h.invoked x) ∧
    xs.Pairwise (fun x y => y ∈ h.completed → ¬h.finish y < h.start x) ∧
    ∀ b ∈ h.completed, ∃ pre post, xs = pre ++ [b] ++ post ∧
      h.answer b = sequential h (pre ++ [b]) b


/-- The transport supplies identities and timing, not a total order. A
commit acknowledgment names a persisted vote. A fresh prepare is
evaluated against a reachable snapshot that retains all votes this voter
acknowledged before the invocation. -/
structure Evidence (h : History) (s : Ledger) where
  run : Run h.invoked s
  unique : h.completed.Nodup
  ack : U64 → Node → Prop
  persisted : ∀ b i, ack b i → s.voted i b
  before : ∀ b, (∃ c, issued s c ∧ b ∈ s.logs c) →
    impl.majority (fun i => ∃ u : Ledger, Reach model u ∧
      impl.allow true b (u.high i) (u.last i) ∧
      ∀ a ∈ h.completed, h.finish a < h.start b → ack a i → u.voted i a)
  response : ∀ b ∈ h.completed, ∃ serving put get : Bool,
    Effect.answer_client ∈ (Driver.client serving (h.request b).cmd.isSome put get).1 ∧
    ((if (h.request b).cmd.isSome then put else get) = true →
      impl.majority (ack b) ∧
      h.answer b = recover (erase h.request (s.logs b)) (h.request b).key)

variable {h : History}

theorem returned (ev : Evidence h s) (m : b ∈ h.completed) :
    majority (ev.ack b) ∧ h.answer b = sequential h (s.logs b) b := by
  obtain ⟨l,p,g,gate,e⟩ := ev.response b m
  obtain ⟨q,eq⟩ := e ((Driver.reply_gate l _ p g).mp gate).2
  rw [correspondence] at q
  unfold recover at eq
  rw [replay_eq] at eq
  exact ⟨q,eq⟩

theorem real_time (ev : Evidence h s) (ma : a ∈ h.completed)
    (mb : ∃ c, issued s c ∧ b ∈ s.logs c) (lt : h.finish a < h.start b) : a < b := by
  have prep := ev.before b mb
  rw [correspondence] at prep
  simp only [model] at prep
  obtain ⟨i,ack,u,r,yes,prev⟩ := overlap (returned ev ma).1 prep
  have bd := bounds r
  exact lt_of_le_of_lt (le_trans (bd.upper i a (prev a ma lt ack)) (bd.bound i)) yes

theorem committed_response (ev : Evidence h s) (m : b ∈ h.completed) :
    chosen model s b :=
  mono (q := fun i => s.voted i b) (returned ev m).1 (ev.persisted b)

/-- Pick the longest observed prefix. No assumption about response order. -/
theorem latest (xs : List U64) (ne : xs ≠ []) : ∃ c ∈ xs, ∀ x ∈ xs, x ≤ c := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨x,by simp,by simp⟩
    obtain ⟨c,m,up⟩ := ih empty
    rcases le_total x c with e | e
    · refine ⟨c,.tail _ m,?_⟩
      intro y my
      rcases List.mem_cons.mp my with rfl | rest
      · exact e
      exact up y rest
    · refine ⟨x,.head _,?_⟩
      intro y my
      rcases List.mem_cons.mp my with rfl | rest
      · exact le_rfl
      exact le_trans (up y rest) e

theorem linearizable (ev : Evidence h s) : Linearizable h := by
  by_cases empty : h.completed = []
  · exact ⟨[],by simp,by simp,by simp,by simp [empty]⟩
  obtain ⟨c,m,up⟩ := latest h.completed empty
  have r := reach ev.run
  have cc := committed_response ev m
  have sent := origin r cc
  have g := good ev.run
  obtain ⟨_,sorted,valid⟩ := g.2 c sent
  unfold Ordered at sorted
  refine ⟨s.logs c,sorted.imp (fun lt => ne_of_lt lt),fun x hx => (valid x hx).1,?_,?_⟩
  · apply sorted.imp_of_mem
    intro x y mx _ lt done reversed
    exact (not_lt.mpr lt.le) (real_time ev done ⟨c,sent,mx⟩ reversed)
  · intro x done
    have cx := committed_response ev done
    obtain ⟨post,eq⟩ := prefix_commit r cx cc (up x done)
    obtain ⟨pre,last⟩ := (g.2 x (origin r cx)).1
    exact ⟨pre,post,by rw [← last,eq],by rw [← last]; exact (returned ev done).2⟩

end Aeneas.Concurrent.Replica.Client
