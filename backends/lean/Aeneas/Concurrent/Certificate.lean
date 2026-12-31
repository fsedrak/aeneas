module
public import Aeneas.Concurrent.Joined
@[expose] public section
open Aeneas.Std

namespace Aeneas.Concurrent.Validation

/-- A supported normal-path fragment after name and place resolution.
The import must preserve effects, their order and the allocation identities. -/
inductive Effect where
  | lock (allocation : Nat)
  | read
  | add (literal : U64)
  | store
  | release
  | unknown
  deriving DecidableEq

structure Source where
  initial : U64
  left : List Effect
  right : List Effect
  joins : List Bool

def locked (n : U64) : List Effect := [.lock 0, .read, .add n, .store, .release]

structure Certificate where
  initial : U64
  left : U64
  right : U64
  first : Bool

def check (s : Source) (c : Certificate) : Bool :=
  decide (s.initial = c.initial ∧ s.left = locked c.left ∧
    s.right = locked c.right ∧ s.joins = [c.first, !c.first])

def project (c : Certificate) : Joined :=
  ⟨.ok c.initial, fun x => x + c.left, fun x => x + c.right, c.first⟩

/-- A read snapshots the protected cell. A store consumes the checked result.
The error case of addition is preserved as a Result, never silently discarded. -/
inductive Section : List Effect → U64 → Result U64 → Prop where
  | guarded (x n : U64) :
      Section [.lock 0, .read, .add n, .store, .release] x (x + n)

def Source.code (s : Source) (i : Bool) := if i then s.right else s.left

inductive Prefix (s : Source) :
    List Bool → List Bool → List Bool → Option Bool → U64 → Prop where
  | init : Prefix s [false,true] [false,true] s.joins none s.initial
  | spawn {i ts ps js o x} : Prefix s (i :: ts) ps js o x → Prefix s ts ps js o x
  | acquire {i ts ps js x} : Prefix s ts ps js none x → i ∉ ts → i ∈ ps →
      Prefix s ts ps js (some i) x
  | release {i ts ps js x y} : Prefix s ts ps js (some i) x →
      Section (s.code i) x (.ok y) → Prefix s ts (ps.erase i) js none y
  | join {i ps js o x} : Prefix s [] ps (i :: js) o x → i ∉ ps → Prefix s [] ps js o x

variable {s : Source} {c : Certificate} {target : Joined}

theorem section_sound (checked : check s c = true) (link : project c = target)
    {i x result} (step : Section (s.code i) x result) :
    target.worker i x = result := by
  subst target
  simp only [check, decide_eq_true_eq] at checked
  cases i <;> simp only [Source.code, Bool.false_eq_true, ↓reduceIte,
    checked.2.1, checked.2.2.1, locked] at step <;> cases step <;> rfl

theorem simulation (checked : check s c = true) (link : project c = target)
    {ts ps js o x} (run : Prefix s ts ps js o x) : target.Reach ts ps js o x := by
  induction run with
  | init =>
    subst target
    simp only [check, decide_eq_true_eq] at checked
    rw [checked.1, checked.2.2.2]
    exact .init rfl
  | spawn _ ih => exact .spawn ih
  | acquire _ a b ih => exact .acquire ih a b
  | release _ op ih => exact .release ih (section_sound checked link op)
  | join _ a ih => exact .join ih a

end Aeneas.Concurrent.Validation
