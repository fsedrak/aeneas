module
public import Aeneas.Concurrent.ReplicaProgram
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica

variable {α : Type}

def owner (b : U64) : Node :=
  match b.val % 3 with
  | 0 => .a
  | 1 => .b
  | _ => .c

/-- Votes and logs record history for the proof. A voter stores only high,
last and the log at last. -/
structure State (α : Type) where
  high : Node → U64 := fun _ => 0#u64
  last : Node → U64 := fun _ => 0#u64
  voted : Node → U64 → Prop := fun _ _ => False
  logs : U64 → List α := fun _ => []

def issued (s : State α) (b : U64) := s.voted (owner b) b
def chosen (r : Rules) (s : State α) (b : U64) := r.majority (fun i => s.voted i b)
def possible (s : State α) (b : U64) := majority (fun i => s.voted i b ∨ s.high i ≤ b)

/-- A possibly delayed promise reports the greatest vote below b. -/
def Receipt (s : State α) (i : Node) (b j : U64) :=
  b ≤ s.high i ∧ j < b ∧ (j = 0#u64 ∨ s.voted i j) ∧
    ∀ t, t < b → s.voted i t → t ≤ j

def Election (r : Rules) (s : State α) (b k : U64) :=
  (∃ i, Receipt s i b k) ∧
  r.majority (fun i => ∃ j, Receipt s i b j ∧ ¬r.better j k)

def promise (s : State α) (i : Node) (b : U64) :=
  {s with high := fun n => if n = i then b else s.high n}

def recordVote (s : State α) (i : Node) (b : U64) (logs : U64 → List α) :=
  {s with last := fun n => if n = i then b else s.last n
          voted := fun n t => s.voted n t ∨ (n = i ∧ t = b)
          logs := logs}

def propose (s : State α) (b k : U64) (xs : List α) :=
  recordVote s (owner b) b (fun t => if t = b then s.logs k ++ xs else s.logs t)

inductive Step (r : Rules) : State α → State α → Prop where
  | prepare {s i b} : r.allow true b (s.high i) (s.last i) → Step r s (promise s i b)
  | issue {s b k xs} : r.allow false b (s.high (owner b)) (s.last (owner b)) →
      Election r s b k → Step r s (propose s b k xs)
  | accept {s i b} : r.allow false b (s.high i) (s.last i) → issued s b →
      Step r s (recordVote s i b s.logs)
  | idle {s} : Step r s s

inductive Reach (r : Rules) : State α → Prop where
  | init : Reach r {}
  | next {s t} : Reach r s → Step r s t → Reach r t

variable {s t : State α} {i : Node} {a b k : U64}

structure Bounds (s : State α) : Prop where
  bound : ∀ n, s.last n ≤ s.high n
  seen : ∀ n, s.last n = 0#u64 ∨ s.voted n (s.last n)
  upper : ∀ n u, s.voted n u → u ≤ s.last n
  origin : ∀ n u, s.voted n u → issued s u
  positive : ∀ n u, s.voted n u → 0#u64 < u

theorem mono {p q : Node → Prop} (h : majority p) (f : ∀ n, p n → q n) :
    majority q := by
  unfold majority at *
  grind

theorem overlap {p q : Node → Prop} (h : majority p) (g : majority q) :
    ∃ n, p n ∧ q n := by
  by_contra e
  unfold majority at *
  grind

theorem prepared (h : Bounds s) (e : s.high i < b) :
    Receipt (promise s i b) i b (s.last i) := by
  exact ⟨by simp [promise], lt_of_le_of_lt (h.bound i) e, h.seen i, fun u _ => h.upper i u⟩

theorem boundsVote (h : Bounds s) (e : b = s.high i ∧ s.last i < b)
    (logs : U64 → List α) (o : issued s b ∨ i = owner b) :
    Bounds (recordVote s i b logs) := by
  rcases e with ⟨rfl,lt⟩
  constructor
  · intro n
    simp only [recordVote]
    split
    · subst n
      exact le_rfl
    · exact h.bound n
  · intro n
    have := h.seen n
    simp only [recordVote]
    split <;> grind
  · intro n u v
    rcases v with v | ⟨rfl,rfl⟩
    · have := h.upper n u v
      simp only [recordVote]
      split
      · subst n
        exact le_trans this lt.le
      · exact this
    · simp [recordVote]
  · intro n u v
    rcases v with v | ⟨_,rfl⟩
    · exact Or.inl (h.origin n u v)
    · rcases o with z | z
      · exact Or.inl z
      · exact Or.inr ⟨z.symm,rfl⟩
  · intro n u v
    rcases v with v | ⟨_,rfl⟩
    · exact h.positive n u v
    · simp at lt ⊢
      grind


theorem bounds (h : Reach model s) : Bounds s := by
  induction h with
  | init => constructor <;> simp
  | @next u _ _ st ih =>
    cases st with
    | idle => exact ih
    | issue e _ => exact boundsVote ih e _ (.inr rfl)
    | accept e o => exact boundsVote ih e _ (.inl o)
    | @prepare n x e =>
      refine ⟨?_, ih.seen, ih.upper, ih.origin, ih.positive⟩
      intro m
      simp only [promise]
      split
      · subst m
        exact le_trans (ih.bound n) (show u.high n < x from e).le
      · exact ih.bound m

theorem possible_before (st : Step model s t) (p : possible t a) : possible s a := by
  apply mono p
  intro n hn
  cases st with
  | idle => exact hn
  | @prepare m x e =>
    rcases hn with v | g
    · exact .inl v
    · right
      simp only [promise] at g
      split at g
      · subst n
        exact le_trans (show s.high m < x from e).le g
      · exact g
  | issue e _ | accept e _ =>
    rcases hn with (v | ⟨rfl,rfl⟩) | g
    · exact .inl v
    · simp only [model, Bool.false_eq_true, ↓reduceIte] at e
      exact .inr e.1.ge
    · exact .inr g

def Safe (s : State α) :=
  ∀ a b, a < b → possible s a → issued s b → issued s a ∧ s.logs a <+: s.logs b

theorem inheritLog (h : Bounds s) (safe : Safe s) (e : Election model s b k)
    (lt : a < b) (p : possible s a) : issued s a ∧ s.logs a <+: s.logs k := by
  obtain ⟨⟨m,_,kb,ok,_⟩,votes⟩ := e
  simp only [model] at votes
  obtain ⟨n,v,j,⟨hi,_,_,mx⟩,le⟩ := overlap p votes
  have va := v.resolve_right (not_le.mpr (lt_of_lt_of_le lt hi))
  have ak := le_trans (mx a lt va) (le_of_not_gt (show ¬k < j from le))
  rcases ak.eq_or_lt with rfl | less
  · exact ⟨h.origin n a va, List.prefix_refl _⟩
  · rcases ok with rfl | vk
    · exact False.elim ((not_lt.mpr (h.positive n a va).le) less)
    · exact safe a k less p (h.origin m k vk)

theorem fresh (h : Bounds s) (e : model.allow false b (s.high (owner b)) (s.last (owner b))) :
    ¬issued s b := by
  intro v
  exact (not_le.mpr (show b = s.high (owner b) ∧ s.last (owner b) < b from e).2)
    (h.upper _ _ v)

theorem safe (h : Reach model s) : Safe s := by
  induction h with
  | init => intro a b _ _ v; exact False.elim v
  | @next u w prev st ih =>
    intro x y lt p v
    have old := possible_before st p
    cases st with
    | idle => exact ih x y lt old v
    | prepare _ => exact ih x y lt old v
    | @accept i b e o =>
      have vy : issued u y := by
        rcases v with z | ⟨_,rfl⟩
        · exact z
        · exact o
      obtain ⟨vx,px⟩ := ih x y lt old vy
      exact ⟨Or.inl vx,px⟩
    | @issue b k xs e election =>
      have new := fresh (bounds prev) e
      rcases v with z | ⟨_,rfl⟩
      · obtain ⟨vx,px⟩ := ih x y lt old z
        have nx : x ≠ b := by intro d; subst x; exact new vx
        have ny : y ≠ b := by intro d; subst y; exact new z
        exact ⟨Or.inl vx,by simpa only [propose, recordVote, nx, ny, ite_false] using px⟩
      · obtain ⟨vx,px⟩ := inheritLog (bounds prev) ih election lt old
        refine ⟨Or.inl vx, ?_⟩
        simp only [propose,recordVote,lt.ne,ite_false,ite_true]
        exact px.trans ⟨xs,rfl⟩


theorem committed (c : chosen model s a) : possible s a :=
  mono (p := fun n => s.voted n a) c (fun _ v => .inl v)

theorem origin (h : Reach model s) (c : chosen model s b) : issued s b := by
  obtain ⟨n,v,_⟩ := overlap (p := fun i => s.voted i b) (q := fun i => s.voted i b) c c
  exact (bounds h).origin n b v

theorem prefix_commit (h : Reach model s) (ca : chosen model s a)
    (cb : chosen model s b) (e : a ≤ b) : s.logs a <+: s.logs b := by
  rcases e.eq_or_lt with rfl | lt
  · exact List.prefix_refl _
  exact (safe h _ _ lt (committed ca) (origin h cb)).2

theorem retained (h : Reach model s) (st : Step model s t) (c : chosen model s a) :
    chosen model t a ∧ t.logs a = s.logs a := by
  constructor
  · apply mono (p := fun n => s.voted n a) (q := fun n => t.voted n a) c
    intro n v
    cases st with
    | idle | prepare _ => exact v
    | issue _ _ | accept _ _ => exact Or.inl v
  · cases st with
    | idle | prepare _ | accept _ _ => rfl
    | @issue b k xs e _ =>
      have d : a ≠ b := by intro z; subst a; exact fresh (bounds h) e (origin h c)
      simp [propose,recordVote,d]

/-- Delayed prepare responses remain valid across any subsequent voter event. -/
theorem delayed (st : Step model s t) (r : Receipt s i b k) : Receipt t i b k := by
  obtain ⟨hi,lt,seen,mx⟩ := r
  cases st with
  | idle => exact ⟨hi,lt,seen,mx⟩
  | @prepare m x e =>
    refine ⟨?_,lt,seen,mx⟩
    simp only [promise]
    split
    · subst i
      exact le_trans hi (show s.high m < x from e).le
    · exact hi
  | issue e _ | accept e _ =>
    refine ⟨hi,lt,seen.imp_right Or.inl,?_⟩
    intro u less v
    rcases v with v | ⟨eq,rfl⟩
    · exact mx _ less v
    · simp only [model, Bool.false_eq_true, ↓reduceIte] at e
      rw [eq,← e.1] at hi
      exact False.elim (not_le.mpr less hi)

/-- No lower ballot can still gather a fresh read quorum. -/
theorem fence (e : Election model s b k) (lt : a < b) :
    ¬majority (fun i => s.high i = a) := by
  intro old
  simp only [model,Election] at e
  obtain ⟨i,eq,_,⟨hi,_⟩,_⟩ := overlap old e.2
  exact not_le.mpr lt (eq ▸ hi)

noncomputable def impl := extracted extracted_replica.program

theorem correspondence : impl = model := rules_eq


abbrev Reply := Node × U64

open scoped Classical in
noncomputable def selectLog (r : Rules) (old new : Reply) :=
  if r.better new.2 old.2 then new else old

theorem maximum (first : Reply) (rest : List Reply) :
    let winner := rest.foldl (selectLog model) first
    winner ∈ first :: rest ∧ ∀ x ∈ first :: rest, x.2 ≤ winner.2 := by
  induction rest generalizing first with
  | nil => simp
  | cons x xs ih =>
    have pair : selectLog model first x ∈ [first,x] ∧
        first.2 ≤ (selectLog model first x).2 ∧ x.2 ≤ (selectLog model first x).2 := by
      unfold selectLog model
      split <;> simp_all only [List.mem_cons, List.not_mem_nil, or_false] <;> grind
    obtain ⟨mem,upper⟩ := ih (selectLog model first x)
    have le := upper _ List.mem_cons_self
    dsimp only [List.foldl_cons]
    constructor
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem pair ⊢
      grind
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | tail
      · exact le_trans pair.2.1 le
      · exact le_trans pair.2.2 le
      · exact upper y (List.mem_cons_of_mem _ tail)

/-- Responses may repeat and arrive in any order. The quorum counts identities. -/
theorem campaign (first : Reply) (rest : List Reply)
    (valid : ∀ x ∈ first :: rest, Receipt s x.1 b x.2)
    (enough : impl.majority (fun n => ∃ j, (n,j) ∈ first :: rest)) :
    Election impl s b (rest.foldl (selectLog impl) first).2 := by
  rw [correspondence] at enough ⊢
  obtain ⟨mem,upper⟩ := maximum first rest
  refine ⟨⟨_,valid _ mem⟩,?_⟩
  apply mono (p := fun n => ∃ j, (n,j) ∈ first :: rest) (q := fun n =>
    ∃ j, Receipt s n b j ∧ ¬model.better j (rest.foldl (selectLog model) first).2) enough
  rintro n ⟨j,h⟩
  exact ⟨j,valid (n,j) h,not_lt.mpr (upper (n,j) h)⟩

theorem acknowledged (acks : List Node) (valid : ∀ n ∈ acks, s.voted n b)
    (enough : impl.majority (fun n => n ∈ acks)) : chosen model s b := by
  rw [correspondence] at enough
  exact mono (p := fun n => n ∈ acks) (q := fun n => s.voted n b) enough valid

end Aeneas.Concurrent.Replica
