module
public import Aeneas.Concurrent.DurableCore
public import Aeneas.Concurrent.DurableProgram
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Durable

structure Row where
  present : Bool := false
  value : U32 := 0#u32
  generation : U32 := 0#u32
  expiry : U64 := 0#u64
  done : Bool := false
  deriving DecidableEq

inductive Command where
  | submit (value : U32)
  | lease (token : U32) (now deadline : U64)
  | reply (value token : U32) (now : U64)

def grant (r : Row) (token : U32) (now deadline : U64) : Prop :=
  r.present = true ∧ r.done = false ∧ r.expiry ≤ now ∧ now < deadline ∧ r.generation < token

def current (r : Row) (v token : U32) (now : U64) : Prop :=
  r.present = true ∧ r.done = false ∧ token ≠ 0#u32 ∧ token = r.generation ∧
    v = r.value ∧ now < r.expiry

instance (r : Row) (t : U32) (n d : U64) : Decidable (grant r t n d) := by
  unfold grant; infer_instance
instance (r : Row) (v t : U32) (n : U64) : Decidable (current r v t n) := by
  unfold current; infer_instance

def spec (r : Row) : Command → Row × Bool
  | .submit v => if r.present then (r,false) else ({present := true, value := v},false)
  | .lease t n d => if grant r t n d then ({r with generation := t, expiry := d},true)
                    else (r,false)
  | .reply v t n => if current r v t n then ({r with done := true},false) else (r,false)

abbrev Raw := Bool × U32 × U32 × U64 × Bool
def pack (r : Row) : Raw := (r.present,r.value,r.generation,r.expiry,r.done)
def unpack (r : Raw) : Row := ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩

def encode : Command → U8 × U32 × U32 × U64 × U64
  | .submit v => (0#u8,v,0#u32,0#u64,0#u64)
  | .lease t n d => (1#u8,0#u32,t,n,d)
  | .reply v t n => (2#u8,v,t,n,0#u64)

theorem transition_spec (r : Row) (cmd : Command) :
    durable_core.transition (pack r) (encode cmd) =
      .ok (pack (spec r cmd).1,(spec r cmd).2) := by
  obtain ⟨present,value,epoch,expiry,done⟩ := r
  cases cmd <;> cases present <;> cases done <;>
    simp [durable_core.transition,encode,pack,spec,grant,current] <;> grind

theorem total (r : Row) (cmd : Command) :
    ∃ result, durable_core.transition (pack r) (encode cmd) = .ok result :=
  ⟨_,transition_spec r cmd⟩

noncomputable def rust (cmd : Command) (r : Row) : Row × Bool :=
  let result := (total r cmd).choose
  (unpack result.1,result.2)

theorem decision (cmd : Command) (r : Row) : rust cmd r = spec r cmd := by
  have h := (transition_spec r cmd).symm.trans (total r cmd).choose_spec
  unfold rust
  rw [← Result.ok_injective h]
  rfl

abbrev Handler := Row → Command → Cut → Option (Row × Option Row)

noncomputable def extracted : Handler := fun r cmd cut =>
  eval (rust cmd) cut extracted_durable.program {disk := r}

def model : Handler := fun r cmd cut => some (atomic r (spec r cmd) cut)

theorem handler_eq : extracted = model := by
  funext r cmd cut
  unfold extracted model extracted_durable.program
  rw [ordered,decision]

end Aeneas.Concurrent.Durable
