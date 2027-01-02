module
public import Aeneas.Concurrent.ConsoleProof
public import Aeneas.Concurrent.EndpointProof
@[expose] public section

open Aeneas.Std Aeneas.Concurrent.Durable
namespace Aeneas.Concurrent.Replica.Client.CLI
open Retry

/-- Socket I/O is indexed by the parsed numeric destination and the complete
request. A missing buffer represents a transport failure. -/
abbrev Network (T : Type) :=
  T → cli.Address → Std.Array U8 9#usize → Result (Option Bytes × T)

variable {T : Type}

def routed (net : Network T) (g : Group3) : Transport T := fun state peer pkt => do
  let dst ← cli.route g peer
  match dst with
  | none => .ok (none,state)
  | some a => net state a pkt

def addressed (net : Network T) (g : Group3) : Transport T := fun state peer pkt =>
  match route g peer with
  | none => .ok (none,state)
  | some a => net state a pkt

theorem routed_eq (net : Network T) (g : Group3) :
    parsed (routed net g) = modelNet (addressed net g) := by
  rw [parsed_eq]
  have e : routed net g = addressed net g := by
    funext state peer pkt
    simp [routed,addressed,route_eq]
  rw [e]

theorem voter_route (g : Group3) (n : Node) :
    cli.route g (index n) = .ok (some (match n with
      | .a => g.1 | .b => g.2.1 | .c => g.2.2)) := by
  rw [route_eq]
  cases n <;> rfl

abbrev Outcome (T : Type) := U8 × Line × T

def once (net : Network T) (state : T) (a : cli.Address) (op : U8) (k v : U32) :
    Result (Outcome T) := do
  let pkt ← wire.client op k v
  let (answer,next) ← net state a pkt
  match answer with
  | none => .ok (1#u8,[],next)
  | some bytes => do
    let r ← cli.response bytes op k
    match r with
    | none => .ok (1#u8,[],next)
    | some msg => do
      let (code,out) ← cli.display buffer [] msg
      .ok (code,out,next)

def onceModel (net : Network T) (state : T) (a : cli.Address) (op : U8) (k v : U32) :
    Result (Outcome T) := do
  let pkt ← wire.client op k v
  let (answer,next) ← net state a pkt
  match answer.bind (fun s => response s op k) with
  | none => .ok (1#u8,[],next)
  | some msg => .ok (exitCode msg,printed msg,next)

theorem once_eq (net : Network T) (state : T) (a : cli.Address) (op : U8) (k v : U32) :
    once net state a op k v = onceModel net state a op k v := by
  simp [once,onceModel,response_eq,display_eq]
  congr 1
  funext pkt
  congr 1
  funext pair
  rcases pair with ⟨_ | bytes,next⟩
  · rfl
  · simp

def command (net : Network T) (state : T) (verb : Bytes) (argc : Usize)
    (addr id value : Bytes) : Result (Outcome T) := do
  let p ← cli.dispatch verb argc addr id value
  match p with
  | none => .ok (1#u8,[],state)
  | some (.Once a op k v) => once net state a op k v
  | some (.Retry g k cmd) => do
    let (result,next) ← retry.run (parsed (routed net g)) state k cmd
    let (code,out) ← render result
    .ok (code,out,next)

def commandModel (net : Network T) (state : T) (verb : Bytes) (argc : Usize)
    (addr id value : Bytes) : Result (Outcome T) :=
  match (request verb argc id value).bind (plan addr) with
  | none => .ok (1#u8,[],state)
  | some (.Once a op k v) => onceModel net state a op k v
  | some (.Retry g k cmd) => do
    let (r,next) ← retry.run (modelNet (addressed net g)) state k cmd
    .ok (0#u8,output r,next)

theorem command_eq (net : Network T) (state : T) (verb : Bytes) (argc : Usize)
    (addr id value : Bytes) :
    command net state verb argc addr id value =
      commandModel net state verb argc addr id value := by
  simp [command,commandModel,dispatch_eq,once_eq,routed_eq,render_eq]

def completed : retry.Output → cli.Completed
  | .Stored i x => .Stored i x
  | .Absent => .Absent
  | .Row i x t d => .Row i x t d

/-- Instantiate the extracted driver interface with the earlier wire, parser
and retry functions. The network supplies only I/O outcomes. -/
def driver (net : Network T) : cli.Driver T where
  once state a op k v := do
    let pkt ← wire.client op k v
    let (answer,next) ← net state a pkt
    match answer with
    | none => .ok (none,next)
    | some bytes => do
      let result ← cli.response bytes op k
      .ok (result,next)
  retry state g k cmd := do
    let (result,next) ← retry.run (parsed (routed net g)) state k cmd
    .ok (completed result,next)

def invoked (net : Network T) (state : T) (verb : Bytes) (argc : Usize)
    (addr id value : Bytes) : Result (Outcome T) := do
  let p ← cli.dispatch verb argc addr id value
  let (code,next,bytes) ← cli.invoke (driver net) buffer state [] p
  .ok (code,bytes,next)

theorem invoked_eq (net : Network T) (state : T) (verb : Bytes) (argc : Usize)
    (addr id value : Bytes) :
    invoked net state verb argc addr id value =
      commandModel net state verb argc addr id value := by
  simp [invoked,dispatch_eq,commandModel]
  cases (request verb argc id value).bind (plan addr) with
  | none => simp [cli.invoke]
  | some p =>
    cases p with
    | Once a op k v =>
      simp [cli.invoke,driver,onceModel]
      congr 1
      funext pkt
      congr 1
      funext pair
      rcases pair with ⟨_ | bytes,next⟩
      · simp
      · simp [response_eq]
        cases response bytes op k <;> simp [display_eq]
    | Retry g k cmd =>
      simp [cli.invoke,driver,routed_eq]
      congr 1
      funext pair
      rcases pair with ⟨r,next⟩
      cases r <;> simp [completed,stored_eq,display_eq,exitCode,printed,output]

variable {h l : History} (g : Group h l)
variable {st : Nat → Ledger} {last : Nat} (e : Execution h st last)

include e in
theorem command_end_to_end (net : Network T) {key : U32} {cmd : Option U32}
    (verb : Bytes) (argc : Usize) (addr id value : Bytes) (group : Group3)
    (input : request verb argc id value = some (retryRequest key cmd))
    (dest : peers addr = some group)
    (s : Script (modelNet (addressed net group)) key cmd)
    (op : U64) (recorded : Recorded s h op g)
    {polls : Nat → Driver.Sample} {start timeout live}
    (elect : Driver.Stable polls start timeout live)
    (window : ∀ n, start ≤ n → (polls n).leader → ∃ leader, Window s.trial n leader) :
    Atomic l ∧ op ∈ l.completed ∧ ∃ n k b, start ≤ n ∧ (polls n).leader ∧ k ≤ n+2 ∧
      b ∈ h.completed ∧ g.tag b = op ∧ Corresponds (disk h ((st last).logs b)) ∧
      invoked net (s.state 0) verb argc addr id value =
        .ok (0#u8,output (visible (l.request op) (l.answer op)),s.state (k+1)) ∧
      visible (l.request op) (l.answer op) =
        view key cmd (disk h ((st last).logs b) key) := by
  obtain ⟨a,m,n,k,b,lo,won,hi,done,tag,corr,out,eq⟩ :=
    client_end_to_end g e s op recorded elect window
  refine ⟨a,m,n,k,b,lo,won,hi,done,tag,corr,?_,eq⟩
  rw [invoked_eq]
  cases cmd <;> simp [commandModel,input,retryRequest,plan,dest,out]

end Aeneas.Concurrent.Replica.Client.CLI
