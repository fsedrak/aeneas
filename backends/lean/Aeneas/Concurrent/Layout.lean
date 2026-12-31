module
public import Aeneas.Concurrent.Certificate
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Validation
namespace Aeneas.Concurrent.Layout

inductive Api where
  | newArc | clone | borrowArc | lock | unwrap | mutable | view | join
  deriving DecidableEq

inductive Projection where
  | fieldZero | indirect | shared | unique
  deriving DecidableEq

/-- Destinations precede sources. Exceptional successors list conditional drops
in order before resume. A second failure in cleanup terminates. -/
inductive Op where
  | init (dst : Nat) (value : U64) (cleanup : List Nat)
  | call (api : Api) (dst src : Nat) (cleanup : List Nat)
  | spawn (handle closure key : Nat) (cleanup : List Nat)
  | capture (closure arc key : Nat)
  | borrow (kind : Projection) (dst src : Nat)
  | add (tmp ptr : Nat) (amount : U64)
  | store (ptr tmp : Nat)
  | drop (place : Nat) (cleanup : List Nat)
  | unit (dst : Nat)
  | move (dst src : Nat)
  | copy (dst src : Nat)
  | read (dst ptr : Nat)
  | ret | panic
  deriving DecidableEq

structure Blocks where
  parent : List Op
  firstKey : Nat
  first : List Op
  secondKey : Nat
  second : List Op
  deriving DecidableEq

/-- One fixed register layout. The Arc is local 1, clones 3 and 8,
handles 6 and 11. Only the order of handle consumption varies. -/
def parent (c : Certificate) (a b : Nat) : List Op :=
  [.init 2 c.initial [], .call .newArc 1 2 [2],
   .borrow .shared 5 1, .borrow .indirect 4 5, .call .clone 3 4 [1],
   .capture 7 3 a, .spawn 6 7 a [7,3,1],
   .borrow .shared 10 1, .borrow .indirect 9 10, .call .clone 8 9 [6,3,1],
   .capture 12 8 b, .spawn 11 12 b [12,8,6,3,1],
   .move 15 (if c.first then 11 else 6),
   .call .join 14 15 [15,11,8,6,3,1], .call .unwrap 13 14 [14,11,8,6,3,1],
   .move 18 (if c.first then 6 else 11),
   .call .join 17 18 [18,11,8,6,3,1], .call .unwrap 16 17 [17,11,8,6,3,1],
   .borrow .shared 26 1, .call .borrowArc 25 26 [11,8,6,3,1],
   .borrow .indirect 24 25, .call .lock 23 24 [11,8,6,3,1],
   .call .unwrap 22 23 [23,11,8,6,3,1], .borrow .shared 21 22,
   .call .view 20 21 [22,11,8,6,3,1], .read 19 20, .drop 22 [11,8,6,3,1],
   .copy 0 19, .drop 11 [8,6,3,1], .drop 8 [6,3,1], .drop 6 [3,1],
   .drop 3 [1], .drop 1 [], .ret]

def child (n : U64) : List Op :=
  [.borrow .fieldZero 7 1, .call .borrowArc 6 7 [1], .borrow .indirect 5 6,
   .call .lock 4 5 [1], .call .unwrap 3 4 [4,1], .borrow .unique 9 3,
   .call .mutable 8 9 [3,1], .add 10 8 n, .store 8 10, .unit 0,
   .drop 3 [1], .drop 1 [], .ret]

def validate (b : Blocks) (c : Certificate) : Bool :=
  decide (b.firstKey ≠ b.secondKey ∧ b.parent = parent c b.firstKey b.secondKey ∧
    b.first = child c.left ∧ b.second = child c.right)

def effects : Op → List Effect
  | .call .lock .. => [.lock 0]
  | .add _ _ n => [.read,.add n]
  | .store .. => [.store]
  | .drop 3 _ => [.release]
  | .panic => [.unknown]
  | _ => []

def decode (b : Blocks) : Source :=
  ⟨match b.parent.head? with | some (.init _ n _) => n | _ => 0#u64,
   b.first.flatMap effects, b.second.flatMap effects,
   b.parent.filterMap (fun op => match op with | .move _ id => some (id == 11) | _ => none)⟩

theorem sound {b c} (ok : validate b c = true) : check (decode b) c = true := by
  simp only [validate, decide_eq_true_eq] at ok
  unfold decode
  rw [ok.2.1, ok.2.2.1, ok.2.2.2]
  apply decide_eq_true
  cases c with
  | mk x l r f => cases f <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem forward {b c t} (ok : validate b c = true) (link : project c = t)
    {ts ps js o x} (run : Prefix (decode b) ts ps js o x) : t.Reach ts ps js o x :=
  simulation (sound ok) link run

end Aeneas.Concurrent.Layout

namespace Aeneas.Concurrent.Layout
/-- Observable operations of one thread. An exceptional exit carries the
conditional cleanup plan. It never counts as a successful join or store. -/
inductive Event where
  | allocate (n : U64)
  | invoke (api : Api)
  | spawn (handle : Nat)
  | checkedAdd (amount : U64)
  | write
  | read
  | drop (slot : Nat)
  | returned
  | panic
  deriving DecidableEq

structure Instruction where
  event : Event
  unwind : Option (List Nat)
  deriving DecidableEq

def lower : Op → Option Instruction
  | .init _ n u => some ⟨.allocate n, some u⟩
  | .call api _ _ u => some ⟨.invoke api, some u⟩
  | .spawn h _ _ u => some ⟨.spawn h, some u⟩
  | .drop p u => some ⟨.drop p, some u⟩
  | .add _ _ n => some ⟨.checkedAdd n, some [3,1]⟩
  | .store .. => some ⟨.write, none⟩
  | .read .. => some ⟨.read, none⟩
  | .ret => some ⟨.returned, none⟩
  | .panic => some ⟨.panic, some []⟩
  | .borrow .. | .capture .. | .copy .. | .move .. | .unit .. => none

inductive Exit where
  | normal
  | resume (cleanup : List Nat)
  | terminate (completed : List Nat) (failed : Nat)

inductive Exceptional : Op → List Nat → Prop where
  | init d n u : Exceptional (.init d n u) u
  | call a d s u : Exceptional (.call a d s u) u
  | spawn h c k u : Exceptional (.spawn h c k u) u
  | drop p u : Exceptional (.drop p u) u
  | overflow t p n : Exceptional (.add t p n) [3,1]
  | panic : Exceptional .panic []

/-- Source observation rules are independent of the lowering function.
Only operations on thread-local names may disappear. -/
inductive LocalOnly : Op → Prop where
  | borrow p d s : LocalOnly (.borrow p d s)
  | capture d s k : LocalOnly (.capture d s k)
  | unit d : LocalOnly (.unit d)
  | move d s : LocalOnly (.move d s)
  | copy d s : LocalOnly (.copy d s)

inductive Normal : Op → Event → Prop where
  | allocate d n u : Normal (.init d n u) (.allocate n)
  | call a d s u : Normal (.call a d s u) (.invoke a)
  | spawn h c k u : Normal (.spawn h c k u) (.spawn h)
  | add t p n : Normal (.add t p n) (.checkedAdd n)
  | store p t : Normal (.store p t) .write
  | read d p : Normal (.read d p) .read
  | drop p u : Normal (.drop p u) (.drop p)
  | ret : Normal .ret .returned

theorem local_erased {op} (h : LocalOnly op) : lower op = none := by cases h <;> rfl

theorem normal_preserved {op a} (h : Normal op a) :
    ∃ u, lower op = some ⟨a,u⟩ ∧ a ≠ .panic := by
  cases h <;> exact ⟨_, rfl, by simp⟩

inductive SourceTrace : List Op → List Event → Exit → Prop where
  | done : SourceTrace [] [] .normal
  | silent {op ops es e} : LocalOnly op → SourceTrace ops es e →
      SourceTrace (op :: ops) es e
  | next {op ops a es e} : Normal op a → SourceTrace ops es e →
      SourceTrace (op :: ops) (a :: es) e
  | fail {op ops u} : Exceptional op u → SourceTrace (op :: ops) [] (.resume u)
  | abort {op ops pre slot rest} : Exceptional op (pre ++ slot :: rest) →
      SourceTrace (op :: ops) [] (.terminate pre slot)

inductive TargetTrace : List Instruction → List Event → Exit → Prop where
  | done : TargetTrace [] [] .normal
  | next {i code es e} : i.event ≠ .panic → TargetTrace code es e →
      TargetTrace (i :: code) (i.event :: es) e
  | fail {a code u} : TargetTrace (⟨a,some u⟩ :: code) [] (.resume u)
  | abort {a code pre slot rest} :
      TargetTrace (⟨a,some (pre ++ slot :: rest)⟩ :: code) [] (.terminate pre slot)

theorem exceptional {op u} (h : Exceptional op u) :
    ∃ a, lower op = some ⟨a, some u⟩ := by cases h <;> exact ⟨_, rfl⟩

theorem preserve {ops es e} (run : SourceTrace ops es e) :
    TargetTrace (ops.filterMap lower) es e := by
  induction run with
  | done => exact .done
  | silent h _ ih => simpa [local_erased h] using ih
  | next h _ ih =>
    obtain ⟨_, eq, ok⟩ := normal_preserved h
    simp [eq]
    exact .next ok ih
  | fail h =>
    obtain ⟨_, eq⟩ := exceptional h
    simp [eq]
    exact .fail
  | abort h =>
    obtain ⟨_, eq⟩ := exceptional h
    simp [eq]
    exact .abort

/-- This sidecar retains fault observations separately from Joined.Reach,
which describes normal prefixes. Every block is covered in full. -/
def plan (c : Certificate) (a b : Nat) :=
  [parent c a b, child c.left, child c.right].map (List.filterMap lower)

theorem covered {b c} (ok : validate b c = true) {ops es e}
    (mem : ops ∈ [b.parent,b.first,b.second]) (run : SourceTrace ops es e) :
    ∃ code ∈ plan c b.firstKey b.secondKey, TargetTrace code es e := by
  simp only [validate, decide_eq_true_eq] at ok
  rw [ok.2.1, ok.2.2.1, ok.2.2.2] at mem
  exact ⟨_, List.mem_map_of_mem mem, preserve run⟩

end Aeneas.Concurrent.Layout
