module
public import Aeneas.Concurrent.SocketProof
@[expose] public section

open Aeneas.Std bindings
namespace Aeneas.Concurrent.Replica.Client.CLI.Concrete.TCP

variable {S : Type}

/-- A finite stream observation. A failed read or the first oversized
chunk terminates immediately, without exposing any partial reply. -/
inductive Receive (src : adapters.Source S) : S → Line → Option V → S → Prop where
  | eof {s t} (read : Adapter.Read src s .Eof t) (v : V) : Receive src s v.val (some v) t
  | failure {s t xs} (read : Adapter.Read src s .Failed t) : Receive src s xs none t
  | overflow {s t b xs} (read : Adapter.Read src s (.Chunk b) t)
      (large : 256 < List.length xs + b.val.length) : Receive src s xs none t
  | chunk {s t u b xs r} (read : Adapter.Read src s (.Chunk b) t)
      (fits : List.length xs + b.val.length ≤ 256)
      (rest : Receive src t (xs ++ b.val) r u) : Receive src s xs r u

private theorem witness {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all [WP.spec_vis]

theorem receive_eq {src : adapters.Source S} {s t xs r}
    (trace : Receive src s xs r t) (v : V) (eq : v.val = xs) :
    tcp.response_loop src s v = .ok (r,t) := by
  induction trace generalizing v with
  | eof read buf =>
    have same := alloc.vec.Vec.ext v buf eq
    unfold tcp.response_loop
    rw [loop]
    simp [tcp.response_loop.body,Adapter.read_result read,same]
  | failure read =>
    unfold tcp.response_loop
    rw [loop]
    simp [tcp.response_loop.body,Adapter.read_result read]
  | @overflow s t b xs read large =>
    obtain ⟨⟨ok,out⟩,feed,no,_⟩ := witness
      (Stream.overflow v (alloc.vec.Vec.deref b) 256#usize (by simpa [eq,alloc.vec.Vec.deref] using large))
    unfold tcp.response_loop
    rw [loop]
    simp [tcp.response_loop.body,Adapter.read_result read,feed,no]
  | @chunk s t u b xs r read fits _ ih =>
    obtain ⟨⟨ok,out⟩,feed,yes,bytes⟩ := witness
      (Stream.feeding v (alloc.vec.Vec.deref b) 256#usize (by simpa [eq,alloc.vec.Vec.deref] using fits))
    have recEq := ih out (by simpa [alloc.vec.Vec.deref,eq] using bytes)
    unfold tcp.response_loop at *
    rw [loop]
    simp [tcp.response_loop.body,Adapter.read_result read,feed,yes]
    simpa [tcp.response_loop.body] using recEq

variable (sys : tcp.System S)

/-- A response requires writing the entire packet and closing the write half.
Interruptions, write errors and zero progress are covered by Transfer. -/
inductive Payload (pkt : Packet) : S → Option V → S → Prop where
  | failed {s t out}
      (write : Adapter.Transfer sys.adaptersSocketInst.SinkInst s (Std.Array.to_slice pkt) false t out) :
      Payload pkt s none t
  | shutdown {s t u out}
      (write : Adapter.Transfer sys.adaptersSocketInst.SinkInst s (Std.Array.to_slice pkt) true t out)
      (close : sys.adaptersSocketInst.close_write t = .ok (false,u)) : Payload pkt s none u
  | read {s t u w out r}
      (write : Adapter.Transfer sys.adaptersSocketInst.SinkInst s (Std.Array.to_slice pkt) true t out)
      (close : sys.adaptersSocketInst.close_write t = .ok (true,u))
      (recv : Receive sys.adaptersSourceInst u [] r w) : Payload pkt s r w

inductive Connected (pkt : Packet) : S → Option V → S → Prop where
  | readFail {s t} (rd : sys.read_timeout s 5000#u64 = .ok (false,t)) : Connected pkt s none t
  | writeFail {s t u} (rd : sys.read_timeout s 5000#u64 = .ok (true,t))
      (wr : sys.write_timeout t 5000#u64 = .ok (false,u)) : Connected pkt s none u
  | delayFail {s t u w} (rd : sys.read_timeout s 5000#u64 = .ok (true,t))
      (wr : sys.write_timeout t 5000#u64 = .ok (true,u))
      (nd : sys.nodelay u true = .ok (false,w)) : Connected pkt s none w
  | ready {s t u w z r} (rd : sys.read_timeout s 5000#u64 = .ok (true,t))
      (wr : sys.write_timeout t 5000#u64 = .ok (true,u))
      (nd : sys.nodelay u true = .ok (true,w))
      (io : Payload sys pkt w r z) : Connected pkt s r z

theorem connected_eq {pkt s t r} (trace : Connected sys pkt s r t) :
    tcp.connected sys s pkt = .ok (r,t) := by
  cases trace with
  | readFail rd => simp [tcp.connected,rd]
  | writeFail rd wr => simp [tcp.connected,rd,wr]
  | delayFail rd wr nd => simp [tcp.connected,rd,wr,nd]
  | ready rd wr nd io =>
    simp [tcp.connected,rd,wr,nd,lift]
    cases io with
    | failed write => simp [(Adapter.transmit_result _ write).1]
    | shutdown write close => simp [(Adapter.transmit_result _ write).1,close]
    | read write close recv =>
      simp [(Adapter.transmit_result _ write).1,close]
      exact receive_eq recv empty (by simp [empty])

inductive Session (addr : Socket) (pkt : Packet) : S → Option V → S → Prop where
  | refused {s t} (call : sys.connect s addr 2000#u64 = .ok (false,t)) : Session addr pkt s none t
  | accepted {s t u w r} (call : sys.connect s addr 2000#u64 = .ok (true,t))
      (body : Connected sys pkt t r u) (release : sys.release u = .ok w) : Session addr pkt s r w

abbrev transport := tcp.Tcp.Insts.BindingsBridgeChannel sys

theorem session_eq {addr pkt s r t} (h : Session sys addr pkt s r t) :
    (transport sys).exchange s addr pkt = .ok (r,t) := by
  cases h with
  | refused call => simp [tcp.Tcp.Insts.BindingsBridgeChannel.exchange,call]
  | accepted call body release =>
    simp [tcp.Tcp.Insts.BindingsBridgeChannel.exchange,call,connected_eq sys body,release]

theorem pause_eq (s : S) : (transport sys).pause s = sys.sleep s 60#u64 := by
  simp [tcp.Tcp.Insts.BindingsBridgeChannel.pause]

open Retry Aeneas.Concurrent.Durable
variable {T : Type} {group : Group3} {key : U32} {cmd : Option U32}
variable (raw : Raw T)

abbrev actual := bridge.Client.Insts.BindingsRetryExchange (transport sys)

def waitMs (peer : U8) : Nat := if peer = 2#u8 then 60 else 0

def waits : Nat → Nat
  | 0 => 0
  | n+1 => waits n + waitMs (index (target n))

theorem rotation (n : Nat) : target (n+3) = target n := by
  simp only [Retry.target]
  cases target n <;> rfl

theorem waits_eq (n : Nat) : waits n = 60 * (n / 3) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => rfl
    | m+3 =>
      have recur := ih m (by grind)
      rw [waits,waits,waits,recur]
      simp only [Retry.target]
      have three (peer : Node) : waitMs (index peer) + waitMs (index (Retry.next peer)) +
          waitMs (index (Retry.next (Retry.next peer))) = 60 := by cases peer <;> rfl
      have sum := three (target m)
      have div : (m+3)/3 = m/3+1 := Nat.add_div_right m (by decide : 0 < 3)
      rw [div]
      grind

/-- Only actual calls, up to and including the first ready observation,
need physical traces. Sleep may change device state independently of I/O. -/
structure Physical (s : Script (modelNet (addressed (network raw) group)) key cmd) where
  state : Nat → S
  events : ∀ i, (∀ j, j < i → ¬ready (s.trial j) j cmd) →
    let peer := index (target i)
    let (op,k,v) := fields key cmd
    ∃ a pkt mid bytes,
      route group peer = some a ∧ wire.client op k v = .ok pkt ∧
      (if peer = 2#u8 then sys.sleep (state i) 60#u64 else .ok (state i)) = .ok mid ∧
      Session sys (destination a) pkt mid bytes (state (i+1)) ∧
      raw (s.state i) (destination a) pkt = (bytes,s.state (i+1))

variable {s : Script (modelNet (addressed (network raw) group)) key cmd}
    (calls : Physical sys raw s)

theorem step_eq (i : Nat) (before : ∀ j, j < i → ¬ready (s.trial j) j cmd)
    {r} (io : (modelNet (addressed (network raw) group)).attempt
      (s.state i) (index (target i)) key cmd = .ok (r,s.state (i+1))) :
    (actual sys).attempt (active group (calls.state i)) (index (target i)) key cmd =
      .ok (r,active group (calls.state (i+1))) := by
  obtain ⟨op,k,v,hf⟩ : ∃ op k v, fields key cmd = (op,k,v) := ⟨_,_,_,rfl⟩
  have ev := calls.events i before
  rw [hf] at ev
  obtain ⟨a,pkt,mid,bytes,dst,packet,delay,trace,logical⟩ := ev
  have req := session_eq sys trace
  change tcp.Tcp.Insts.BindingsBridgeChannel.exchange sys mid (destination a) pkt = _ at req
  simp [modelNet,addressed,network,hf,packet,dst,logical] at io
  simp [bridge.Client.Insts.BindingsRetryExchange.attempt,active,route_eq,dst,
    tcp.Tcp.Insts.BindingsBridgeChannel.pause,delay,fields_eq,hf,bridge.rpc,socket_eq,packet,req]
  cases bytes with
  | none => simp_all
  | some buf =>
    simp [response_eq] at io ⊢
    rcases hr : response (alloc.vec.Vec.deref buf) op k with _ | (_ | _ | _ | _) <;> simp [hr,classify] at io ⊢ <;> exact io

theorem history (k : Nat) (hit : ready (s.trial k) k cmd)
    (early : ∀ j, j < k → ¬ready (s.trial j) j cmd) :
    Attempts (actual sys) key cmd 0 (active group (calls.state 0)) k
      (view key cmd (s.trial k).row) (active group (calls.state (k+1))) := by
  suffices ∀ i, i ≤ k →
      Attempts (actual sys) key cmd i (active group (calls.state i)) k
        (view key cmd (s.trial k).row) (active group (calls.state (k+1))) from this 0 (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    obtain ⟨r,io,yes,_⟩ := s.io k early
    obtain ⟨eq,valid⟩ := yes hit
    apply Attempts.stop (step_eq sys raw calls k early io)
    rw [eq]
    exact observe _ _ _ valid
  | of_succ i lt ih =>
    have before := fun j hj => early j (lt_trans hj lt)
    obtain ⟨r,io,_,miss⟩ := s.io i before
    exact .again (step_eq sys raw calls i before io) (miss_none (miss (early i lt))) ih

def run (state : S) (p : Option cli.Plan) : Result (Outcome S) := do
  let (code,bytes,t) ← bridge.run (transport sys) state p
  .ok (code,bytes.val,t)

theorem retried (k : Nat) (hit : ready (s.trial k) k cmd)
    (early : ∀ j, j < k → ¬ready (s.trial j) j cmd) :
    run sys (calls.state 0) (some (.Retry group key cmd)) =
      .ok (0#u8,output (view key cmd (s.trial k).row),calls.state (k+1)) := by
  have loopEq : retry.run (actual sys) (active group (calls.state 0)) key cmd =
      .ok (view key cmd (s.trial k).row,active group (calls.state (k+1))) :=
    Retry.extracted (history sys raw calls k hit early)
  generalize view key cmd (s.trial k).row = v at *
  obtain ⟨b,hb,eb⟩ := fits _ (output_bound v)
  unfold run bridge.run
  rw [show bindings.alloc.vec.VecU8.Insts.BindingsCliSink = sink from rfl]
  unfold active actual at loopEq
  cases v <;> simp [cli.invoke,bridge.Client.Insts.BindingsCliDriver.retry,
    loopEq,display,stored,exitCode,printed,output,empty] at hb eb ⊢
  all_goals simp [hb,eb]

def client (s : S) (verb : Bytes) (argc : Usize) (addr id value : Bytes) :
    Result (Outcome S) := do
  let p ← cli.dispatch verb argc addr id value
  run sys s p


theorem invalid (t : S) : run sys t none = .ok (1#u8,[],t) := by
  simp [run,bridge.run,cli.invoke]

theorem once {a : cli.Address} {op : U8} {k v : U32} {pkt t r u}
    (encode : wire.client op k v = .ok pkt)
    (trace : Session sys (destination a) pkt t r u) :
    run sys t (some (.Once a op k v)) =
      .ok (match r.bind (fun bytes => response (alloc.vec.Vec.deref bytes) op k) with
        | none => (1#u8,[],u)
        | some msg => (exitCode msg,printed msg,u)) := by
  have req := session_eq sys trace
  change tcp.Tcp.Insts.BindingsBridgeChannel.exchange sys t (destination a) pkt = _ at req
  unfold run bridge.run
  rw [show bindings.alloc.vec.VecU8.Insts.BindingsCliSink = sink from rfl]
  simp [cli.invoke,bridge.Client.Insts.BindingsCliDriver.once,bridge.rpc,
    socket_eq,encode,req,response_eq,display]
  cases r with
  | none => simp
  | some bytes =>
    simp
    cases response (alloc.vec.Vec.deref bytes) op k with
    | none => simp
    | some msg =>
      obtain ⟨b,hb,eb⟩ := fits _ (printed_bound msg)
      simp [hb,eb]

variable {h l : History} (g : Group h l)
variable {st : Nat → Ledger} {last : Nat} (e : Execution h st last)

include e in
theorem tcp_end_to_end {key : U32} {cmd : Option U32}
    (verb : Bytes) (argc : Usize) (addr id value : Bytes) (group : Group3)
    (input : request verb argc id value = some (retryRequest key cmd))
    (dest : peers addr = some group)
    (s : Script (modelNet (addressed (network raw) group)) key cmd)
    (phys : Physical sys raw s)
    (op : U64) (recorded : Recorded s h op g)
    {polls : Nat → Driver.Sample} {start timeout live}
    (elect : Driver.Stable polls start timeout live)
    (window : ∀ n, start ≤ n → (polls n).leader → ∃ leader, Window s.trial n leader) :
    Atomic l ∧ op ∈ l.completed ∧ ∃ n k b, start ≤ n ∧ (polls n).leader ∧ k ≤ n+2 ∧
      waits (k+1) = 60 * ((k+1) / 3) ∧ b ∈ h.completed ∧ g.tag b = op ∧ Corresponds (disk h ((st last).logs b)) ∧
      client sys (phys.state 0) verb argc addr id value =
        .ok (0#u8,output (visible (l.request op) (l.answer op)),phys.state (k+1)) ∧
      visible (l.request op) (l.answer op) =
        view key cmd (disk h ((st last).logs b) key) := by
  obtain ⟨n,k,lo,won,hi,hit,early,_⟩ := progress s elect window
  have result := retried sys raw phys k hit early
  obtain ⟨b,m,same,keyEq,cmdEq,valueEq⟩ := recorded.match_call k hit early
  have done : op ∈ l.completed := by rw [g.results]; exact List.mem_map.mpr ⟨b,m,same⟩
  have answer := (g.record b m).2
  rw [same] at answer
  obtain ⟨atomic,_,rows⟩ := safety g e
  obtain ⟨corr,read⟩ := rows b m
  refine ⟨atomic,done,n,k,b,lo,won,hi,waits_eq _,m,same,corr,?_,?_⟩
  · have dispatched : cli.dispatch verb argc addr id value = .ok (some (.Retry group key cmd)) := by
      cases cmd <;> simp [dispatch_eq,input,retryRequest,plan,dest]
    rw [answer]
    simp [client,dispatched,result,valueEq,visible,keyEq,cmdEq]
  · rw [answer,read]
    simp [visible,keyEq,cmdEq]

end Aeneas.Concurrent.Replica.Client.CLI.Concrete.TCP
