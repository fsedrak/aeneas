module
public import Aeneas.Concurrent.Monitor
@[expose] public section
namespace Aeneas.Concurrent.Recovery

/-- The monitor owns scheduling. Its two hooks run before admission and
    between take and publication, respectively. -/
inductive Op where
  | seen | queue | loopStart | jobs | someOrBreak | insertId | ifFresh
  | enqueue | endIf | again | loopEnd
  | inclusive | attempt | spawn | process | panicUnless | join | commitOnOk
  deriving DecidableEq

structure Program where
  monitor : Monitor.Program
  admission : List Op
  attempts : List Op

def decode (p : Program) : Option Monitor.Policy := do
  guard (p.admission = [.seen,.queue,.loopStart,.jobs,.someOrBreak,.insertId,.ifFresh,
    .enqueue,.endIf,.again,.loopEnd])
  guard (p.attempts = [.inclusive,.loopStart,.attempt,.someOrBreak,.spawn,.process,
    .panicUnless,.join,.commitOnOk,.again,.loopEnd])
  let .positiveWorkers :: .positiveCapacity :: .distinct :: parent := p.monitor.parent | none
  let .loopStart :: .receive :: .someOrBreak :: .recover :: worker := p.monitor.consumer | none
  Monitor.decode {p.monitor with
    parent := .positiveWorkers :: .positiveCapacity :: parent
    consumer := .loopStart :: .receive :: .someOrBreak :: .process :: worker}

variable {α β κ : Type}

/-- Lowered hash-set insertion. The list represents set membership only. -/
def admit [DecidableEq κ] (key : α → κ) (seen : List κ) : List α → List α
  | [] => []
  | j :: rest => if key j ∈ seen then admit key seen rest
                 else j :: admit key (key j :: seen) rest

/-- Independent specification. The earliest occurrence overrides every
    subsequent submission with that ID, including conflicting payloads. -/
def first [DecidableEq κ] (key : α → κ) : List α → List α
  | [] => []
  | j :: rest => j :: (first key rest).filter (fun x => decide (key x ≠ key j))

section
variable [DecidableEq κ] (key : α → κ)

theorem admission (seen : List κ) (jobs : List α) :
    admit key seen jobs = (first key jobs).filter (fun j => decide (key j ∉ seen)) := by
  induction jobs generalizing seen with
  | nil => rfl
  | cons j jobs ih =>
    by_cases h : key j ∈ seen
    · simp [admit,first,h,ih,List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases e : key x = key j <;> simp [e,h]
    · simp [admit,first,h,ih,List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases e : key x = key j <;> simp [e,h]

theorem unique (jobs : List α) : ((first key jobs).map key).Nodup := by
  induction jobs with
  | nil => exact .nil
  | cons j jobs ih =>
    simp only [first,List.map_cons,List.nodup_cons]
    constructor
    · simp
    · exact ih.sublist (List.filter_sublist.map _)

theorem covers (id : κ) (jobs : List α) :
    id ∈ (first key jobs).map key ↔ id ∈ jobs.map key := by
  induction jobs with
  | nil => simp [first]
  | cons j jobs ih =>
    simp only [first,List.map_cons,List.mem_cons]
    rw [← ih]
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    grind
end

/-- Result of joining the child for a single attempt. None represents a
    panic before publication. The supervisor still owns j on that edge. -/
def retry (child : α → Nat → Option β) (j : α) (i : Nat) : Nat → Option β × Nat
  | 0 => (child j i,i)
  | left + 1 =>
    match child j i with
    | some x => (some x,i)
    | none => retry child j (i+1) left

inductive Attempts (child : α → Nat → Option β) (j : α) :
    Nat → Nat → Option β × Nat → Prop where
  | ok (i left x) : child j i = some x → Attempts child j i left (some x,i)
  | exhausted (i) : child j i = none → Attempts child j i 0 (none,i)
  | crash (i left r) : child j i = none → Attempts child j (i+1) left r →
      Attempts child j i (left+1) r

variable {child : α → Nat → Option β} {j : α} {i left : Nat} {r : Option β × Nat}

theorem attempts_iff : Attempts child j i left r ↔ retry child j i left = r := by
  constructor
  · intro h
    induction h with
    | ok i left x e => cases left <;> simp [retry,e]
    | exhausted i e => simp [retry,e]
    | crash i left r e _ ih => simp [retry,e,ih]
  · rintro rfl
    induction left generalizing i with
    | zero =>
      cases h : child j i with
      | none => simpa [retry,h] using Attempts.exhausted i h
      | some x => simpa [retry,h] using Attempts.ok i 0 x h
    | succ left ih =>
      cases h : child j i with
      | none => simpa [retry,h] using Attempts.crash i left _ h (@ih (i+1))
      | some x => simpa [retry,h] using Attempts.ok i (left+1) x h

theorem retry_bounds (h : Attempts child j i left r) :
    i ≤ r.2 ∧ r.2 ≤ i + left ∧ child j r.2 = r.1 ∧
    (r.1 = none → r.2 = i + left) ∧
    ∀ a, i ≤ a → a < r.2 → child j a = none := by
  induction h <;> simp_all <;> grind

end Aeneas.Concurrent.Recovery
