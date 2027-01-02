import Aeneas.Concurrent.PeerInterleaving
import Aeneas.Concurrent.PeerProof
import Aeneas.Concurrent.IngressProof
import Aeneas.Concurrent.TcpProof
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

theorem electionSample : Stable awake 0 650 (fun _ => True) := by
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

namespace RetryExamples
open Client.Retry
open ExampleHistory

def collapse : Group h h where
  tag _ := 3#u64
  request _ := rfl
  invoked _ _ := rfl
  start _ := le_rfl
  unique _ _ _ _ _ bad := by contradiction
  results := rfl
  distinct := by simp [h]
  record _ _ := ⟨le_rfl,rfl⟩

example : compact collapse [1#u64,2#u64,3#u64] = [3#u64] := by decide
example : disk h (compact collapse [1#u64,2#u64,3#u64]) =
    disk h [1#u64,2#u64,3#u64] := replay collapse _ (by decide)
example : Atomic h := logical collapse (client_linearizability sample)
example : retry.observe 7#u32 (some 42#u32) (.Found 7#u32 13#u32 1#u32 false) =
    .ok (some (.Stored 7#u32 13#u32)) := by rfl
example : retry.observe 7#u32 none (.Found 7#u32 13#u32 8#u32 true) =
    .ok (some (.Row 7#u32 13#u32 8#u32 true)) := by rfl
example : retry.observe 7#u32 none (.Found 8#u32 13#u32 8#u32 true) =
    .ok none := wrong_key _ _ _ _ _ _ (by decide)

def online : Trial where
  server := .a
  connected := true
  serving := true
  intact := true
  capacity := true
  state := {}
  ballot := 3#u64
  live _ := True
  row := {present := true,value := 42#u32}

example : ¬ready {online with live := fun i => i = .a} 0 none :=
  minority _ _ _ (by simp [majority])
example : ¬ready {online with intact := false} 0 (some 42#u32) := by simp [ready_iff]
example : ¬ready {online with capacity := false} 0 (some 42#u32) := by simp [ready_iff]
example : ¬ready {online with connected := false} 0 none := by simp [ready_iff]
example : ¬ready {online with serving := false} 0 none := by simp [ready_iff]

/-- A pending first call, two other peers and a successful retry. -/
def attempts4 : retry.Exchange Nat where
  attempt n _ _ _ := .ok (if n < 3 then .Pending else .Found 7#u32 42#u32 9#u32 true, n+1)

example : retry.run attempts4 0 7#u32 (some 42#u32) = .ok (.Stored 7#u32 42#u32,4) := by
  apply extracted (n := 0) (m := 3)
  exact .again (t := 1) (r := .Pending) rfl rfl
    (.again (t := 2) (r := .Pending) rfl rfl
      (.again (t := 3) (r := .Pending) rfl rfl
        (.stop (r := .Found 7#u32 42#u32 9#u32 true) rfl rfl)))

example : Tick h states 4 (states 5) := .interrupt (.crash .a)
example : Tick h states 5 (states 6) := .interrupt (.restart .a)
example : Tick h states 6 (states 7) := .interrupt .timeout
def trial (n : Nat) : Trial :=
  {online with connected := decide (0 < n), row := {present := true, value := 42#u32, generation := 9#u32, done := true}}

theorem recovered (n : Nat) (after : 0 < n) : Window trial n .a := by
  constructor
  intro k lo _ _
  exact ⟨rfl,decide_eq_true (lt_of_lt_of_le after lo),rfl,rfl,rfl,
    bounds .init,Or.inl ⟨trivial,trivial⟩,trivial,fun _ _ => (by decide : 0#u64 < 3#u64)⟩

theorem hit3 : ready (trial 3) 3 (some 42#u32) := by
  apply (ready_iff ..).mpr
  exact ⟨rfl,rfl,rfl,rfl,rfl,wins (s := {}) (live := fun _ => True) (b := 3#u64)
    (bounds .init) (Or.inl ⟨trivial,trivial⟩) trivial (fun _ _ => (by decide : 0#u64 < 3#u64))⟩

def four : Script attempts4 7#u32 (some 42#u32) where
  state n := n
  trial := trial
  io n previous := by
    have le : n ≤ 3 := Nat.le_of_not_gt (fun later => previous 3 later hit3)
    by_cases hit : n = 3
    · subst n
      exact ⟨_,rfl,fun _ => ⟨rfl,fun _ => rfl⟩,fun miss => False.elim (miss hit3)⟩
    have fail : ¬ready (trial n) n (some 42#u32) := by
      rw [ready_iff]
      match n with
      | 0 => simp [trial,online]
      | 1 | 2 => simp [trial,online,Retry.target,Retry.next]
      | _+3 => grind
    exact ⟨.Pending,by simp [attempts4,show n < 3 by grind],
      fun h => False.elim (fail h),fun _ => .lost⟩

example : ∃ k, k ≤ 3 ∧ retry.run attempts4 0 7#u32 (some 42#u32) =
    .ok (view 7#u32 (some 42#u32) (trial k).row,k+1) := by
  have window (n : Nat) (_ : 0 ≤ n) (won : (awake n).leader) :
      ∃ leader, Window four.trial n leader :=
    ⟨.a,recovered n (by simpa [awake] using won)⟩
  obtain ⟨_,k,_,_,_,_,before,result⟩ := progress four electionSample window
  exact ⟨k,Nat.le_of_not_gt (fun later => before 3 later hit3),result⟩
end RetryExamples
#print axioms Client.Retry.observe
#print axioms Client.Retry.wrong_key
#print axioms Client.Retry.no_absent_write
#print axioms Client.Retry.rotate
#print axioms Client.Retry.fair
#print axioms Client.Retry.extracted
#print axioms Client.Retry.ready_iff
#print axioms Client.Retry.miss_none
#print axioms Client.Retry.first
#print axioms Client.Retry.window_hit
#print axioms Client.Retry.progress
#print axioms Client.Retry.minority
#print axioms Client.Retry.Group.completed
#print axioms Client.Retry.snoc
#print axioms Client.Retry.retained_id
#print axioms Client.Retry.extends_order
#print axioms Client.Retry.disk_append
#print axioms Client.Retry.fixed_value
#print axioms Client.Retry.posted
#print axioms Client.Retry.already
#print axioms Client.Retry.duplicate
#print axioms Client.Retry.replay
#print axioms Client.Retry.answer_prefix
#print axioms Client.Retry.logical_order
#print axioms Client.Retry.logical
#print axioms Client.Retry.tick_step
#print axioms Client.Retry.readback
#print axioms Client.Retry.tagged
#print axioms Client.Retry.chosen_at_end
#print axioms Client.Retry.model_answer
#print axioms Client.Retry.safety
#print axioms Client.Retry.client_end_to_end

open Client.CLI

private def token (s : String) (h : (ascii s).length ≤ 256) : Bytes :=
  Slice.from (ascii s) (le_trans h (by agrind))

example : cli.request (token "retry-submit" (by decide)) 5#usize
    (token "+007" (by decide)) (token "42" (by decide)) =
    .ok (some (.Submit true 7#u32 42#u32)) := by
  rw [request_eq]
  rfl

example : cli.response (token "OK 7 42 2 true\n" (by decide)) 12#u8 7#u32 =
    .ok (some (.Found 7#u32 42#u32 2#u32 true)) := by
  rw [response_eq]
  rfl

example : cli.response (token "OK 8 42 2 true\n" (by decide)) 12#u8 7#u32 = .ok none := by
  rw [response_eq]
  rfl

example : cli.response (token "ABSENT\n" (by decide)) 11#u8 7#u32 = .ok none := by
  rw [response_eq]
  rfl

#print axioms Client.CLI.pop_eq
#print axioms Client.CLI.strip_eq
#print axioms Client.CLI.exact_eq
#print axioms Client.CLI.digit_eq
#print axioms Client.CLI.scan_eq
#print axioms Client.CLI.num_eq
#print axioms Client.CLI.small_eq
#print axioms Client.CLI.flag_eq
#print axioms Client.CLI.unsigned_eq
#print axioms Client.CLI.argument_eq
#print axioms Client.CLI.request_eq
#print axioms Client.CLI.row_eq
#print axioms Client.CLI.status_eq
#print axioms Client.CLI.response_eq
#print axioms Client.CLI.fields_eq
#print axioms Client.CLI.request_roundtrip
#print axioms Client.CLI.single_eq
#print axioms Client.CLI.parsed_eq
#print axioms Client.CLI.cli_end_to_end

example : cli.dispatch (token "status" (by decide)) 3#usize
    (token "127.0.0.1:9000" (by decide)) (token "" (by decide)) (token "" (by decide)) =
    .ok (some (.Once ⟨false,2130706433#u128,0#u32,9000#u16⟩ 10#u8 0#u32 0#u32)) := by
  rw [dispatch_eq]
  rfl

example : cli.endpoint (token "1.2.3.4:65536" (by decide)) 0#u8 = .ok none := by
  rw [endpoint_eq]
  rfl

example : cli.display buffer [] (.Found 7#u32 42#u32 2#u32 true) =
    .ok (0#u8,ascii "OK 7 42 2 true\n") := by
  rw [display_eq]
  simp [exitCode,printed,rowBytes]
  rw [digits.eq_def 7, digits.eq_def 42, digits.eq_def 2]
  simp
  rw [digits.eq_def 4]
  rfl

example : cli.display buffer [] .NoQuorum = .ok (3#u8,ascii "NO_QUORUM\n") := by
  rw [display_eq]
  rfl

#print axioms Client.CLI.starts_eq
#print axioms Client.CLI.octet_eq
#print axioms Client.CLI.ipv4_eq
#print axioms Client.CLI.hex_eq
#print axioms Client.CLI.shift4
#print axioms Client.CLI.extend_eq
#print axioms Client.CLI.hextet_eq
#print axioms Client.CLI.shift_eq
#print axioms Client.CLI.upper_eq
#print axioms Client.CLI.put_eq
#print axioms Client.CLI.component_eq
#print axioms Client.CLI.double_eq
#print axioms Client.CLI.slot_eq
#print axioms Client.CLI.ipv6_eq
#print axioms Client.CLI.host_eq
#print axioms Client.CLI.endpoint_eq
#print axioms Client.CLI.peers_eq
#print axioms Client.CLI.route_eq
#print axioms Client.CLI.dispatch_eq
#print axioms Client.CLI.text_eq
#print axioms Client.CLI.byte_eq
#print axioms Client.CLI.decimal_eq
#print axioms Client.CLI.field_eq
#print axioms Client.CLI.row_line_eq
#print axioms Client.CLI.display_eq
#print axioms Client.CLI.stored_eq
#print axioms Client.CLI.render_eq
#print axioms Client.CLI.routed_eq
#print axioms Client.CLI.voter_route
#print axioms Client.CLI.once_eq
#print axioms Client.CLI.command_eq
#print axioms Client.CLI.invoked_eq
#print axioms Client.CLI.command_end_to_end

#print axioms Client.CLI.Concrete.emit_append
#print axioms Client.CLI.Concrete.emit_nil
#print axioms Client.CLI.Concrete.push
#print axioms Client.CLI.Concrete.text
#print axioms Client.CLI.Concrete.decimal_eq
#print axioms Client.CLI.Concrete.field_eq
#print axioms Client.CLI.Concrete.row_eq
#print axioms Client.CLI.Concrete.stored
#print axioms Client.CLI.Concrete.join
#print axioms Client.CLI.Concrete.display
#print axioms Client.CLI.Concrete.digits_bound
#print axioms Client.CLI.Concrete.short64
#print axioms Client.CLI.Concrete.short32
#print axioms Client.CLI.Concrete.printed_bound
#print axioms Client.CLI.Concrete.output_bound
#print axioms Client.CLI.Concrete.fits
#print axioms Client.CLI.Concrete.socket_eq
#print axioms Client.CLI.Concrete.packet_ok
#print axioms Client.CLI.Concrete.rpc_eq
#print axioms Client.CLI.Concrete.attempt_eq
#print axioms Client.CLI.Concrete.attempts
#print axioms Client.CLI.Concrete.rejected
#print axioms Client.CLI.Concrete.once
#print axioms Client.CLI.Concrete.retried
#print axioms Client.CLI.Concrete.invalid_input
#print axioms Client.CLI.Concrete.one_shot
#print axioms Client.CLI.Concrete.concrete_end_to_end
#print axioms Client.CLI.Concrete.be128
#print axioms Client.CLI.Concrete.v4_host
#print axioms Client.CLI.Concrete.endpoint_roundtrip

-- The third attempt incurs the first delay, even when it succeeds.
example : Client.CLI.Concrete.TCP.waits 2 = 0 := by rfl
example : Client.CLI.Concrete.TCP.waits 3 = 60 := by rfl
example : Client.CLI.Concrete.TCP.waits 1000 = 19980 := by
  rw [Client.CLI.Concrete.TCP.waits_eq]

#print axioms Client.CLI.Concrete.TCP.receive_eq
#print axioms Client.CLI.Concrete.TCP.connected_eq
#print axioms Client.CLI.Concrete.TCP.session_eq
#print axioms Client.CLI.Concrete.TCP.pause_eq
#print axioms Client.CLI.Concrete.TCP.rotation
#print axioms Client.CLI.Concrete.TCP.waits_eq
#print axioms Client.CLI.Concrete.TCP.step_eq
#print axioms Client.CLI.Concrete.TCP.history
#print axioms Client.CLI.Concrete.TCP.retried
#print axioms Client.CLI.Concrete.TCP.invalid
#print axioms Client.CLI.Concrete.TCP.once
#print axioms Client.CLI.Concrete.TCP.tcp_end_to_end

#print axioms Ingress.listener
#print axioms Ingress.client_route
#print axioms Ingress.peer_route
#print axioms Ingress.reject_peer
#print axioms Ingress.drain_eq
#print axioms Ingress.capacity
#print axioms Ingress.serve_eq
#print axioms Ingress.failed
#print axioms Ingress.enqueue
#print axioms Ingress.server_end_to_end

#print axioms Peer.decision
#print axioms Peer.parts9
#print axioms Peer.decoded
#print axioms Peer.malformed
#print axioms Peer.invalid_tag
#print axioms Peer.record_tag
#print axioms Peer.tags_ok
#print axioms Peer.accept
#print axioms Peer.prepare
#print axioms Peer.ping
#print axioms Peer.refused
#print axioms Peer.ignored
#print axioms Peer.blocked
#print axioms Peer.exchange
#print axioms Peer.callback_eq
#print axioms Peer.handles
#print axioms Peer.native_end_to_end
#print axioms Peer.writes
#print axioms Peer.reply_io

#print axioms Peer.Interleaving.recorded
#print axioms Peer.Interleaving.responds
#print axioms Peer.Interleaving.callback
#print axioms Peer.Interleaving.preserves
#print axioms Peer.Interleaving.refine_step
#print axioms Peer.Interleaving.arbitrary_prefix
#print axioms Peer.Interleaving.replay_serial
#print axioms Peer.Interleaving.consumes
#print axioms Peer.Interleaving.at_most_one
#print axioms Peer.Interleaving.end_to_end
#print axioms Peer.Interleaving.no_double_lock
#print axioms Peer.Interleaving.no_early_release
#print axioms Peer.Interleaving.no_send_under_guard
#print axioms Peer.Interleaving.no_duplicate_finish
#print axioms Peer.Interleaving.survives
#print axioms Peer.Interleaving.winner
#print axioms Peer.Interleaving.recovery
#print axioms Peer.Interleaving.any_waiter
#print axioms Peer.Interleaving.delayed_reply
