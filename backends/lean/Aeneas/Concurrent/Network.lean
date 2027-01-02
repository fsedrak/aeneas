module
public import Aeneas.Concurrent.DurableProof
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Durable

structure Packet where
  id : U32
  value : U32
  token : U32
  deriving DecidableEq

/-- In-flight datagrams are a bag. The scheduler chooses any occurrence,
    including an old one sent before the coordinator restarted. -/
structure World where
  disk : U32 → Row := fun _ => {}
  requests : List Packet := []
  replies : List Packet := []
  online : Bool := true
  connected : Bool := true

inductive Action where
  | input (id : U32) (cmd : Command) (cut : Cut)
  | work (p : Packet)
  | duplicate (reply : Bool) (p : Packet)
  | lose (reply : Bool) (p : Packet)
  | link (up : Bool)
  | power (up : Bool)

def write (disk : U32 → Row) (id : U32) (r : Row) : U32 → Row :=
  fun j => if j = id then r else disk j

def update (s : World) (id : U32) (rest : List Packet) (cut : Cut)
    (result : Option (Row × Option Row)) : World :=
  match result with
  | none => s
  | some (r,send) =>
    {s with
      disk := write s.disk id r
      online := decide (cut = .normal)
      replies := rest
      requests := match send with
        | none => s.requests
        | some row => ⟨id,row.value,row.generation⟩ :: s.requests}

def consume (s : World) (id : U32) : Command → Option (List Packet)
  | .reply v token _ =>
    let p : Packet := ⟨id,v,token⟩
    if s.connected = true ∧ p ∈ s.replies then some (s.replies.erase p) else none
  | _ => some s.replies

def stepWith (respond : Packet → Packet) (h : Handler) (s : World) : Action → World
  | .input id cmd cut =>
    if s.online then
      match consume s id cmd with
      | none => s
      | some rest => update s id rest cut (h (s.disk id) cmd cut)
    else s
  | .work p =>
    if s.connected = true ∧ p ∈ s.requests then
      {s with requests := s.requests.erase p, replies := respond p :: s.replies}
    else s
  | .duplicate true p => if p ∈ s.replies then {s with replies := p :: s.replies} else s
  | .duplicate false p => if p ∈ s.requests then {s with requests := p :: s.requests} else s
  | .lose true p => {s with replies := s.replies.erase p}
  | .lose false p => {s with requests := s.requests.erase p}
  | .power up => {s with online := up}
  | .link up => {s with connected := up}

abbrev step := stepWith id

theorem worker_total (p : Packet) :
    ∃ reply, durable_core.respond (p.id,p.value,p.token) = .ok reply := by
  unfold durable_core.respond
  exact ⟨_,rfl⟩

noncomputable def worker (p : Packet) : Packet :=
  let r := (worker_total p).choose
  ⟨r.1,r.2.1,r.2.2⟩

theorem worker_eq : worker = id := by
  funext p
  have h : durable_core.respond (p.id,p.value,p.token) = .ok (p.id,p.value,p.token) := by rfl
  have eq := Result.ok_injective (h.symm.trans (worker_total p).choose_spec)
  unfold worker
  rw [← eq]
  rfl

noncomputable def deployed (s : World) (actions : List Action) :=
  actions.foldl (stepWith worker extracted) s

def replay (h : Handler) (s : World) (actions : List Action) :=
  actions.foldl (step h) s

/-- One action can install at most one new obligation or resolve one.
    A re-lease may only increase the generation and keeps the payload. -/
inductive Delta : Row → Row → Prop where
  | same (r) : Delta r r
  | newJob (r : Row) (v) : r.present = false → Delta r {present := true,value := v}
  | reassign (r : Row) (t d) : r.present = true → r.done = false → r.generation < t →
      Delta r {r with generation := t, expiry := d}
  | complete (r : Row) : r.present = true → r.done = false → Delta r {r with done := true}

theorem spec_change (r : Row) (cmd : Command) : Delta r (spec r cmd).1 := by
  cases cmd with
  | submit v =>
    cases h : r.present
    · simpa [spec,h] using Delta.newJob r v h
    · simp [spec,h]; exact .same _
  | lease t n d =>
    by_cases h : grant r t n d
    · simp [spec,h]
      exact .reassign _ _ _ h.1 h.2.1 h.2.2.2.2
    · simp [spec,h]; exact .same _
  | reply v t n =>
    by_cases h : current r v t n
    · simp [spec,h]; exact .complete _ h.1 h.2.1
    · simp [spec,h]; exact .same _

theorem one_key (s : World) (a : Action) :
    (step model s a).disk = s.disk ∨
    ∃ id r, (step model s a).disk = write s.disk id r ∧ Delta (s.disk id) r := by
  cases a with
  | input id cmd cut =>
    simp only [step,stepWith]
    split
    · split
      · exact .inl rfl
      · right
        refine ⟨id,(atomic (s.disk id) (spec (s.disk id) cmd) cut).1,rfl,?_⟩
        cases cut with
        | before => exact .same _
        | after | normal => exact spec_change _ _
    · exact .inl rfl
  | duplicate b p => cases b <;> left <;> simp only [step,stepWith] <;> split <;> rfl
  | work => left; simp only [step,stepWith]; split <;> rfl
  | lose b p => cases b <;> exact .inl rfl
  | link | power => exact .inl rfl

theorem per_key (s : World) (a : Action) (id : U32) :
    Delta (s.disk id) ((step model s a).disk id) := by
  rcases one_key s a with e | ⟨j,r,e,h⟩
  · rw [e]; exact .same _
  · rw [e,write]
    split
    · subst j; exact h
    · exact .same _

end Aeneas.Concurrent.Durable
