import Aeneas.Concurrent.AdapterProof
open Aeneas.Std Aeneas.Concurrent.Replica

def first : State Entry := promise (promise {} .a 3#u64) .b 3#u64
def work : List Entry := [(7#u32,.submit 42#u32), (7#u32,.lease 1#u32 0#u64 10#u64)]
def localVote := propose first 3#u64 0#u64 work
def quorumVote := recordVote localVote .b 3#u64 localVote.logs
def second := promise (promise quorumVote .b 7#u64) .c 7#u64
def retry : List Entry := [(7#u32,.lease 2#u32 10#u64 20#u64),
  (7#u32,.reply 42#u32 1#u32 11#u64), (7#u32,.reply 42#u32 2#u32 12#u64)]
def successor := propose second 7#u64 3#u64 retry
def finalState := recordVote successor .c 7#u64 successor.logs

theorem firstElection : Election model first 3#u64 0#u64 := by
  have r (n : Node) (h : n = .a ∨ n = .b) : Receipt first n 3#u64 0#u64 := by
    rcases h with rfl | rfl <;> exact ⟨le_rfl,by decide,.inl rfl,by simp [first,promise]⟩
  have a := r .a (.inl rfl)
  have b := r .b (.inr rfl)
  exact ⟨⟨.a,a⟩,.inl ⟨⟨_,a,lt_irrefl _⟩,⟨_,b,lt_irrefl _⟩⟩⟩

theorem restartElection : Election model second 7#u64 3#u64 := by
  have b : Receipt second .b 7#u64 3#u64 := by
    refine ⟨le_rfl,by decide,.inr (Or.inr ⟨rfl,rfl⟩),?_⟩
    intro t _ v
    rcases v with (v | ⟨_,rfl⟩) | ⟨_,rfl⟩
    · exact False.elim v
    · exact le_rfl
    · exact le_rfl
  have c : Receipt second .c 7#u64 0#u64 := by
    refine ⟨le_rfl,by decide,.inl rfl,?_⟩
    simp [second,promise,quorumVote,recordVote,localVote,propose,first,show owner 3#u64 = .a by rfl]
  exact ⟨⟨.b,b⟩,.inr (.inl ⟨⟨_,b,lt_irrefl _⟩,⟨_,c,by change ¬3#u64 < 0#u64; decide⟩⟩)⟩

example : Reach impl finalState := by
  rw [correspondence]
  have p : Reach model first := .next (.next .init (.prepare (by unfold model; dsimp; decide)))
    (.prepare (by unfold model; dsimp; decide))
  have q : Reach model localVote := .next p (.issue (by unfold model; dsimp; decide) firstElection)
  have r : Reach model quorumVote := .next q (.accept (by unfold model; dsimp; decide) (.inr ⟨rfl,rfl⟩))
  have t : Reach model second := .next (.next r (.prepare (by unfold model; dsimp; decide)))
    (.prepare (by unfold model; dsimp; decide))
  have u : Reach model successor := .next t (.issue (by unfold model; dsimp; decide) restartElection)
  exact .next u (.accept (by unfold model; dsimp; decide) (.inr ⟨rfl,rfl⟩))

example : ¬chosen impl localVote 3#u64 := by
  rw [correspondence]
  simp [chosen,model,majority,localVote,propose,recordVote,first,promise,show owner 3#u64 = .a by rfl]

example : chosen impl finalState 7#u64 := by
  rw [correspondence]
  exact .inr (.inl ⟨.inl (.inr ⟨rfl,rfl⟩),.inr ⟨rfl,rfl⟩⟩)

example : recover (finalState.logs 7#u64) 7#u32 = ⟨true,42#u32,2#u32,20#u64,true⟩ := by
  unfold recover
  rw [replay_eq]
  rfl

example : ¬impl.majority (fun i => i ∈ [Node.a,.a,.a]) := by
  rw [correspondence]
  simp [model,majority]

example : run false 7#u64 7#u64 3#u64 [.read,.decide,.reply,.sync] = .ok none := by
  simp [run,execute,advance_eq]

#print axioms ordered
#print axioms correspondence
#print axioms campaign
#print axioms acknowledged
#print axioms delayed
#print axioms retained
#print axioms fence
#print axioms prefix_commit
#print axioms verified
#print axioms failover

-- A real single-command campaign, including the local-first accept.
def candidate := propose first 3#u64 0#u64 [(7#u32,.submit 42#u32)]
def accepted := recordVote candidate .b 3#u64 candidate.logs

example : Trace {} accepted := by
  have p : Trace {} first := .next (.next .start
    (.promiseAck (by rw [correspondence]; unfold model; dsimp; decide)))
    (.promiseAck (by rw [correspondence]; unfold model; dsimp; decide))
  have v : Event first candidate := by
    have e := Event.leader (s := first) (b := 3#u64) (rest := [(.b,0#u64)])
      (some (7#u32,.submit 42#u32)) (.a,0#u64) rfl
      (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨le_rfl,by decide,.inl rfl,by simp [first,promise]⟩)
      (by
        rw [correspondence]
        exact .inl ⟨⟨0#u64,by simp⟩,⟨0#u64,by simp⟩⟩)
      (by rw [correspondence]; unfold model; dsimp; decide)
    simp only [correspondence,List.foldl_cons,List.foldl_nil,selectLog] at e
    split at e <;> exact e
  exact .next (.next p v) (.follower (.inr ⟨rfl,rfl⟩)
    (by rw [correspondence]; unfold model; dsimp; decide))

#print axioms publish
#print axioms across_restarts

open Aeneas.Concurrent.Replica.Driver Aeneas.Concurrent.Replica.Client

example : Effect.install ∉ (phase true true false).1 := by decide
example : Effect.answer_client ∉ (client true false true false).1 := by decide
example : Effect.answer_client ∉ (client true true false true).1 := by decide
example : Effect.elect ∉ (poll false false).1 := by decide
example : Effect.elect ∈ (poll false true).1 := by decide
example : Effect.elect ∉ (poll true true).1 := by decide

def awake (t : Nat) : Sample where
  leader := decide (0 < t)
  elapsed := 650
  voters := {}
  floor := 0#u64
  ballot := 3#u64

example : Stable awake 0 650 (fun _ => True) := by
  have due (n) : attempts 650 (awake n) ↔ n = 0 := by
    simp [attempts,polling,awake]
    split <;> simp_all
    grind
  constructor
  · exact .inl ⟨trivial,trivial⟩
  · exact fun _ _ => bounds .init
  · exact fun _ _ => trivial
  · intro n _
    exact (by decide : 0#u64 < 3#u64)
  · intro n _ skip off
    simp [awake] at off
    exact False.elim (skip ((due n).mpr off))
  · intro n m _ lt a b
    have := (due m).mp b
    grind
  · intro n m _ lt a b
    have := (due m).mp b
    grind
  · intro n _ _ _
    simp [awake]

namespace ExampleHistory

def req (_ : U64) : Request := ⟨7#u32,some (.submit 42#u32)⟩
def h : History where
  request := req
  invoked b := b = 3#u64
  completed := [3#u64]
  start _ := 0
  finish _ := 4
  answer _ := {present := true,value := 42#u32}

def u : Ledger := promise {} .a 3#u64
def v := promise u .b 3#u64
def w := propose v 3#u64 0#u64 [3#u64]
def z := recordVote w .b 3#u64 w.logs
def states : Nat → Ledger
  | 0 => {}
  | 1 => u
  | 2 => v
  | 3 => w
  | _ => z

theorem cert : Election impl v 3#u64 0#u64 := by
  rw [correspondence]
  have a : Receipt v .a 3#u64 0#u64 := ⟨le_rfl,by decide,.inl rfl,by simp [v,u,promise]⟩
  have b : Receipt v .b 3#u64 0#u64 := ⟨le_rfl,by decide,.inl rfl,by simp [v,u,promise]⟩
  exact ⟨⟨.a,a⟩,.inl ⟨⟨_,a,lt_irrefl _⟩,⟨_,b,lt_irrefl _⟩⟩⟩

theorem fresh3 : impl.allow true 3#u64 0#u64 0#u64 := by
  rw [correspondence]; unfold model; dsimp; decide

theorem yes3 : impl.allow false 3#u64 3#u64 0#u64 := by
  rw [correspondence]; unfold model; dsimp; decide

def sample : Schedule h states 4 where
  initial := rfl
  step n lt := by
    match n with
    | 0 => exact .prepare (i := .a) fresh3
    | 1 => exact .prepare (i := .b) fresh3
    | 2 => exact .issue (xs := [3#u64]) yes3 cert
    | 3 => exact .accept (i := .b) yes3 (.inr ⟨rfl,rfl⟩)
    | _+4 => grind
  tags := by
    have a : Run h.invoked u := .prepare .init fresh3
    have b : Run h.invoked v := .prepare a fresh3
    have c : Run h.invoked w := .send b rfl yes3 cert
    exact .accept c yes3 (.inr ⟨rfl,rfl⟩)
  distinct := by simp [h]
  prepare b mem := by
    obtain ⟨c,sent,m⟩ := mem
    have eq : b = 3#u64 := by
      change b ∈ z.logs c at m
      simp [z,w,v,u,recordVote,propose,promise] at m
      exact m.2
    subst b
    have yes := fresh3
    rw [correspondence] at yes ⊢
    exact .inl ⟨⟨0,le_rfl,by decide,yes,rfl⟩,⟨1,by decide,by decide,yes,rfl⟩⟩
  replies b := if b = 3#u64 then [.a,.b] else []
  durable b i m := by
    split at m
    · subst b
      simp at m
      rcases m with rfl | rfl
      · exact Or.inl (.inr ⟨rfl,rfl⟩)
      · exact Or.inr ⟨rfl,rfl⟩
    · contradiction
  finished := by simp [h]
  gate b m := by
    obtain rfl := List.mem_singleton.mp m
    refine ⟨true,?_⟩
    dsimp only
    rw [reply_gate]
    simp [correspondence,model,majority]
  readback b m := by
    obtain rfl := List.mem_singleton.mp m
    unfold recover
    rw [replay_eq]
    rfl

example : Linearizable h := client_linearizability sample
end ExampleHistory

#print axioms tcp
#print axioms udp
#print axioms drain
#print axioms heartbeats
#print axioms scans
#print axioms polling
#print axioms install_gate
#print axioms reply_gate
#print axioms wins
#print axioms eventual_election
#print axioms Client.real_time
#print axioms Client.erasure
#print axioms Client.client_linearizability


namespace TransportChecks

example : wire.route 1#u8 7#u64 true false = .ok false := by simp [wire.route]
example : wire.valid_reply 2#u8 7#u64 1#u8 7#u64 7#u64 false = .ok false := by
  simp [wire.valid_reply]
example : wire.recovery 1364209713#u32 3#u64 4#u64 true true true = .ok false := by
  simp [wire.recovery]
example : wire.size_ok 29#u32 = .ok true := (Wire.aligned _).mpr (by decide)
example : wire.size_ok 30#u32 ≠ .ok true := by rw [Ne,Wire.aligned]; decide
example : Transport.reboot false true false (Transport.afterCut 4) = some false := rfl
example : Transport.reboot false true false (Transport.afterCut 5) = some true := rfl
example : Transport.transaction true 3#u64 ⟨0#u64,0#u64,[]⟩ [] false = .ok none :=
  Transport.foreign_peer _ _ _ _

end TransportChecks

#print axioms Wire.request_roundtrip
#print axioms Wire.response_roundtrip
#print axioms Wire.client_roundtrip
#print axioms Wire.packet_roundtrip
#print axioms Wire.job_roundtrip
#print axioms Wire.times_roundtrip
#print axioms Wire.snapshot_roundtrip
#print axioms Wire.length_roundtrip
#print axioms Wire.admission
#print axioms Wire.response_valid
#print axioms Wire.worker_valid
#print axioms Wire.restore
#print axioms Wire.change
#print axioms Wire.mirror
#print axioms Wire.aligned
#print axioms Transport.server
#print axioms Transport.client_gate
#print axioms Transport.classified
#print axioms Transport.barriers
#print axioms Transport.crash_atomic
#print axioms Transport.durable
#print axioms Transport.rejected
#print axioms Transport.process
#print axioms Transport.installed_log
#print axioms Transport.foreign_peer
#print axioms Transport.ack
#print axioms Transport.deliver
#print axioms Transport.entry_eq
#print axioms Transport.log_eq
#print axioms Transport.completed
#print axioms Transport.snapshot_valid
#print axioms Transport.ping
#print axioms Transport.worker_exchange
#print axioms Transport.allow_tcp
#print axioms Transport.step_tcp
#print axioms Transport.reach_tcp
#print axioms Transport.tcp_verified
#print axioms Stream.loop_path
#print axioms Stream.release
#print axioms Stream.assembled
#print axioms Stream.client_width
#print axioms Stream.size
#print axioms Stream.overflow
#print axioms Stream.encode_request
#print axioms Stream.encode_reply
#print axioms Stream.request_sound
#print axioms Stream.reply_sound
#print axioms Stream.request_complete
#print axioms Stream.reply_complete
#print axioms Stream.blocked
#print axioms Stream.no_splice
#print axioms Stream.records_width
#print axioms Stream.request_ok
#print axioms Stream.response_ok
#print axioms Stream.framed_prepare
#print axioms Stream.framed_verified
#print axioms Adapter.start
#print axioms Adapter.progress
#print axioms Adapter.transfer
#print axioms Adapter.transmit_result
#print axioms Adapter.packet
#print axioms Adapter.read_result
#print axioms Adapter.drain_eq
#print axioms Adapter.receive_result
#print axioms Adapter.publish_iff
#print axioms Adapter.disk_path
#print axioms Adapter.failure_atomic
#print axioms Adapter.link_eq
#print axioms Adapter.send_failed
#print axioms Adapter.persist_eq
#print axioms Adapter.call_eq
#print axioms Adapter.reply_eq
#print axioms Adapter.no_reply
#print axioms Adapter.create_failed
#print axioms Adapter.io_prepare
#print axioms Adapter.io_verified
#print axioms Adapter.reload_exact
#print axioms Adapter.restart
