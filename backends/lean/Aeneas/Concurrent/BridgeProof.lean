module
public import Aeneas.Concurrent.SinkProof
public import Aeneas.Concurrent.CommandProof
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Durable bindings
namespace Aeneas.Concurrent.Replica.Client.CLI.Concrete
open Retry

abbrev Socket := bindings.core.net.socket_addr.SocketAddr
abbrev Packet := Std.Array U8 9#usize

def destination (a : cli.Address) : Socket :=
  if a.v6 then .V6 ⟨⟨core.num.U128.to_be_bytes a.bits⟩,a.port,0#u32,a.scope⟩
  else .V4 ⟨⟨core.num.U32.to_be_bytes (UScalar.cast .U32 a.bits)⟩,a.port⟩

theorem socket_eq (a : cli.Address) : bridge.socket a = .ok (destination a) := by
  simp [bridge.socket,destination,lift,
    bindings.core.net.ip_addr.Ipv4Addr.Insts.CoreConvertFromArrayU84.from,
    bindings.core.net.ip_addr.Ipv6Addr.Insts.CoreConvertFromArrayU816.from,
    bindings.core.net.socket_addr.SocketAddrV4.new,bindings.core.net.socket_addr.SocketAddrV6.new]
  split <;> rfl

/-- A returned exchange carries the complete received vector or an I/O
failure. Pausing is a stuttering step in the logical network state. -/
abbrev Raw (T : Type) := T → Socket → Packet → Option V × T
variable {T : Type} (raw : Raw T)

def channel : bridge.Channel T where
  exchange t a pkt := .ok (raw t a pkt)
  pause t := .ok t

def network : Network T := fun t a pkt =>
  let (bytes,u) := raw t (destination a) pkt
  .ok (bytes.map alloc.vec.Vec.deref,u)

theorem packet_ok (op : U8) (k v : U32) : ∃ pkt, wire.client op k v = .ok pkt := by
  simp [wire.client,lift,Array.index_usize]

theorem rpc_eq (t : T) (a : cli.Address) (op : U8) (k v : U32) :
    bridge.rpc (channel raw) t a op k v = (driver (network raw)).once t a op k v := by
  obtain ⟨pkt,h⟩ := packet_ok op k v
  simp [bridge.rpc,socket_eq,channel,driver,network,h]
  rcases raw t (destination a) pkt with ⟨_ | bytes,u⟩ <;> simp [response_eq]

abbrev exchange := bridge.Client.Insts.BindingsRetryExchange (channel raw)
def active (g : Group3) (t : T) : bridge.Client T := ⟨t,some g⟩

theorem attempt_eq (g : Group3) (t : T) (peer : U8) (key : U32) (cmd : Option U32) :
    (exchange raw).attempt (active g t) peer key cmd =
      (do let (r,u) ← (modelNet (addressed (network raw) g)).attempt t peer key cmd
          Result.ok (r,active g u)) := by
  obtain ⟨op,k,v,hf⟩ : ∃ op k v, fields key cmd = (op,k,v) := ⟨_,_,_,rfl⟩
  obtain ⟨pkt,h⟩ := packet_ok op k v
  have pause : (channel raw).pause t = .ok t := rfl
  simp [bridge.Client.Insts.BindingsRetryExchange.attempt,active,route_eq,fields_eq,hf,
    pause,rpc_eq,driver,modelNet,addressed,network,h]
  cases route g peer with
  | none => simp
  | some a =>
    simp
    rcases raw t (destination a) pkt with ⟨_ | bytes,u⟩ <;> simp [response_eq]
    rcases response (alloc.vec.Vec.deref bytes) op k with _ | (_ | _ | _ | _) <;> rfl

theorem attempts {g : Group3} {k : U32} {cmd : Option U32} {n m : Nat} {s t : T} {v : retry.Output}
    (h : Attempts (modelNet (addressed (network raw) g)) k cmd n s m v t) :
    Attempts (exchange raw) k cmd n (active g s) m v (active g t) := by
  induction h with
  | stop io ok => exact .stop (by rw [attempt_eq,io]; simp) ok
  | again io miss _ ih => exact .again (by rw [attempt_eq,io]; simp) miss ih

def run (s : T) (p : Option cli.Plan) : Result (Outcome T) := do
  let (code,bytes,t) ← bridge.run (channel raw) s p
  .ok (code,bytes.val,t)

theorem rejected (s : T) : run raw s none = .ok (1#u8,[],s) := by
  simp [run,bridge.run,cli.invoke]

theorem once (s : T) (a : cli.Address) (op : U8) (k v : U32) :
    run raw s (some (.Once a op k v)) = onceModel (network raw) s a op k v := by
  obtain ⟨pkt,h⟩ := packet_ok op k v
  unfold run bridge.run
  rw [show bindings.alloc.vec.VecU8.Insts.BindingsCliSink = sink from rfl]
  simp [cli.invoke,bridge.Client.Insts.BindingsCliDriver.once,rpc_eq,driver,
    onceModel,network,h,response_eq,display]
  rcases raw s (destination a) pkt with ⟨_ | bytes,u⟩ <;> simp
  cases response (alloc.vec.Vec.deref bytes) op k with
  | none => simp
  | some r =>
    obtain ⟨b,hb,eb⟩ := fits _ (printed_bound r)
    simp [hb,eb]

theorem retried {g : Group3} {k : U32} {cmd : Option U32} {m : Nat} {s t : T} {v : retry.Output}
    (h : Attempts (modelNet (addressed (network raw) g)) k cmd 0 s m v t) :
    run raw s (some (.Retry g k cmd)) = .ok (0#u8,output v,t) := by
  have loopEq : retry.run (exchange raw) (active g s) k cmd = .ok (v,active g t) :=
    Retry.extracted (attempts raw h)
  obtain ⟨b,hb,eb⟩ := fits _ (output_bound v)
  unfold run bridge.run
  rw [show bindings.alloc.vec.VecU8.Insts.BindingsCliSink = sink from rfl]
  unfold active exchange at loopEq
  cases v <;> simp [cli.invoke,bridge.Client.Insts.BindingsCliDriver.retry,
    loopEq,display,stored,exitCode,printed,output,empty] at hb eb ⊢
  all_goals simp [hb,eb]

def client (s : T) (verb : Bytes) (argc : Usize) (addr id value : Bytes) :
    Result (Outcome T) := do
  let p ← cli.dispatch verb argc addr id value
  run raw s p

theorem invalid_input (s : T) (verb : Bytes) (argc : Usize) (addr id value : Bytes)
    (bad : (request verb argc id value).bind (plan addr) = none) :
    client raw s verb argc addr id value = .ok (1#u8,[],s) := by
  simp [client,dispatch_eq,bad,rejected]

theorem one_shot (s : T) (verb : Bytes) (argc : Usize) (addr id value : Bytes)
    {a op k v}
    (ok : (request verb argc id value).bind (plan addr) = some (.Once a op k v)) :
    client raw s verb argc addr id value =
      commandModel (network raw) s verb argc addr id value := by
  simp [client,dispatch_eq,ok,once,commandModel]

variable {h l : History} (g : Group h l)
variable {st : Nat → Ledger} {last : Nat} (e : Execution h st last)

include e in
theorem concrete_end_to_end {key : U32} {cmd : Option U32}
    (verb : Bytes) (argc : Usize) (addr id value : Bytes) (group : Group3)
    (input : request verb argc id value = some (retryRequest key cmd))
    (dest : peers addr = some group)
    (s : Script (modelNet (addressed (network raw) group)) key cmd)
    (op : U64) (recorded : Recorded s h op g)
    {polls : Nat → Driver.Sample} {start timeout live}
    (elect : Driver.Stable polls start timeout live)
    (window : ∀ n, start ≤ n → (polls n).leader → ∃ leader, Window s.trial n leader) :
    Atomic l ∧ op ∈ l.completed ∧ ∃ n k b, start ≤ n ∧ (polls n).leader ∧ k ≤ n+2 ∧
      b ∈ h.completed ∧ g.tag b = op ∧ Corresponds (disk h ((st last).logs b)) ∧
      client raw (s.state 0) verb argc addr id value =
        .ok (0#u8,output (visible (l.request op) (l.answer op)),s.state (k+1)) ∧
      visible (l.request op) (l.answer op) =
        view key cmd (disk h ((st last).logs b) key) := by
  obtain ⟨n,k,lo,won,hi,hit,early,_⟩ := progress s elect window
  have result := retried raw (Retry.first s k hit early)
  obtain ⟨b,m,same,keyEq,cmdEq,valueEq⟩ := recorded.match_call k hit early
  have done : op ∈ l.completed := by rw [g.results]; exact List.mem_map.mpr ⟨b,m,same⟩
  have answer := (g.record b m).2
  rw [same] at answer
  obtain ⟨atomic,_,rows⟩ := safety g e
  obtain ⟨corr,read⟩ := rows b m
  refine ⟨atomic,done,n,k,b,lo,won,hi,m,same,corr,?_,?_⟩
  · have dispatched : cli.dispatch verb argc addr id value = .ok (some (.Retry group key cmd)) := by
      cases cmd <;> simp [dispatch_eq,input,retryRequest,plan,dest]
    rw [answer]
    simp [client,dispatched,result,valueEq,visible,keyEq,cmdEq]
  · rw [answer,read]
    simp [visible,keyEq,cmdEq]

end Aeneas.Concurrent.Replica.Client.CLI.Concrete
