module
public import Aeneas.Concurrent.ReplicaEndToEnd
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica.Driver
open extracted_replica

inductive Exit where | done | back | leave | invalid deriving DecidableEq

/-- One path up to a return, break or back edge. A new iteration
samples fresh readiness, peer and clock values. -/
def path (g : Effect → Bool) : Code → List Effect × Exit
  | .stop => ([],.done)
  | .again => ([],.back)
  | .leave => ([],.leave)
  | .act op next => let r := path g next; (op :: r.1,r.2)
  | .test op yes no =>
    let r := if g op then path g yes else path g no
    (op :: r.1,r.2)
  | .repeatBody body next =>
    let r := path g body
    if r.2 == .leave then
      let t := path g next
      (r.1 ++ t.1,t.2)
    else r

theorem tcp (ready : Bool) :
    path (fun _ => ready) listen_loop =
      (if ready then [.receive_tcp,.dispatch] else [.receive_tcp],.back) := by
  cases ready <;> rfl

theorem udp (valid : Bool) :
    path (fun _ => valid) worker_loop =
      (if valid then [.receive_udp,.reply_udp] else [.receive_udp],.back) := by
  cases valid <;> rfl

def scan (code : Code) : Nat → Option (List Effect)
  | 0 => if (path (fun _ => false) code).2 == .done then some [] else none
  | n+1 =>
    let r := path (fun _ => true) code
    if r.2 == .back then (scan code n).map (r.1 ++ ·) else none

theorem drain (received current : Bool) :
    path (fun op => if op == .receive_result then received else current) inbox_loop =
      (if received then
         if current then ([.receive_result,.current_result,.commit_result],.done)
         else ([.receive_result,.current_result],.back)
       else ([.receive_result],.done)) := by
  cases received <;> cases current <;> rfl

theorem heartbeats :
    scan heartbeat_loop 3 = some (List.replicate 3 [.more_peers,.ping]).flatten := rfl

theorem scans :
    scan prepare_loop 3 = some (List.replicate 3 [.more,.prepare_peer]).flatten ∧
    scan accept_loop 3 = some (List.replicate 3 [.more,.accept_peer]).flatten := by
  exact ⟨rfl,rfl⟩

def poll (leader due : Bool) := path (fun op => match op with
  | .refresh => leader | .expired => due | _ => false) election_loop

theorem polling (leader due : Bool) :
    poll leader due =
    (if leader then [.refresh,.pulse,.jobs,.clients]
     else if due then [.refresh,.expired,.elect,.clients]
     else [.refresh,.expired,.clients],.back) := by
  cases leader <;> cases due <;> rfl

def phase (p localOK a : Bool) := path (fun op => match op with
  | .promises => p | .local_accept => localOK | .accepted => a | _ => false)
  extracted_replica.campaign

theorem install_gate (p l a : Bool) :
    .install ∈ (phase p l a).1 ↔ p ∧ l ∧ a := by
  cases p <;> cases l <;> cases a <;> decide

theorem campaign_order : phase true true true =
    ([.prepare_loop,.promises,.local_accept,.accept_loop,.accepted,.install],.done) := rfl

theorem failed_campaign (p l a : Bool) (fail : ¬(p ∧ l ∧ a)) :
    phase p l a =
    (if !p then [.prepare_loop,.promises]
      else if !l then [.prepare_loop,.promises,.local_accept]
      else [.prepare_loop,.promises,.local_accept,.accept_loop,.accepted],.done) := by
  cases p <;> cases l <;> cases a <;> first | rfl | exact False.elim (fail ⟨rfl,rfl,rfl⟩)

def client (leader write put get : Bool) := path (fun op => match op with
  | .serving => leader | .writing => write | .submit_round => put | .read_round => get
  | _ => false) transact

theorem reply_gate (leader write put get : Bool) :
    .answer_client ∈ (client leader write put get).1 ↔
      leader ∧ (if write then put else get) = true := by
  cases leader <;> cases write <;> cases put <;> cases get <;> decide

/- In a stable interval every live voter sees the same fresh ballot,
persists the promise, and receives the corresponding accept before interference. -/
open scoped Classical in
noncomputable def votePath (s : State Unit) (live : Node → Prop) (b : U64) :=
  let prep := fun i => live i ∧ impl.allow true b (s.high i) (s.last i)
  let ack := fun i => prep i ∧ impl.allow false b b (s.last i)
  phase (decide (impl.majority prep)) (decide (ack (owner b))) (decide (impl.majority ack))

theorem wins {s : State Unit} {live : Node → Prop} {b : U64}
    (h : Bounds s) (q : majority live) (self : live (owner b))
    (above : ∀ i, live i → s.high i < b) :
    .install ∈ (votePath s live b).1 := by
  classical
  unfold votePath
  rw [correspondence]
  simp only [install_gate]
  have yes (n) (l : live n) := lt_of_le_of_lt (h.bound n) (above n l)
  refine ⟨decide_eq_true ?_,decide_eq_true ?_,decide_eq_true ?_⟩
  · simp only [model]
    apply mono q
    exact fun n l => ⟨l,above n l⟩
  · exact ⟨⟨self,above _ self⟩,rfl,yes _ self⟩
  · simp only [model]
    apply mono q
    exact fun n l => ⟨⟨l,above n l⟩,trivial,yes n l⟩


/-- One sample per completed driver iteration. A candidate that continues
to lose must keep polling. Contact resets the elapsed timer. -/
structure Sample where
  leader : Bool
  elapsed : Nat
  voters : State Unit
  ballot : U64
  floor : U64

def attempts (t : Nat) (x : Sample) :=
  Effect.elect ∈ (poll x.leader (decide (t ≤ x.elapsed))).1

/-- After stabilization a single live candidate has a quiet interval with
a responsive majority. Each failed scan learns their old promises, and
only this candidate can increase them between consecutive attempts. -/
structure Stable (run : Nat → Sample) (start timeout : Nat) (live : Node → Prop) : Prop where
  quorum : majority live
  bounded : ∀ n, start ≤ n → Bounds (run n).voters
  ownerLive : ∀ n, start ≤ n → live (owner (run n).ballot)
  freshBallot : ∀ n, start ≤ n → (run n).floor < (run n).ballot
  clock : ∀ n, start ≤ n → ¬attempts timeout (run n) → (run n).leader = false →
    (run n).elapsed < (run (n+1)).elapsed
  feedback : ∀ n m, start ≤ n → n < m → attempts timeout (run n) →
    attempts timeout (run m) → (∀ k, n < k → k < m → ¬attempts timeout (run k)) →
    ∀ i, live i → max (run n).ballot ((run n).voters.high i) ≤ (run m).floor
  quiet : ∀ n m, start ≤ n → n < m → attempts timeout (run n) →
    attempts timeout (run m) → (∀ k, n < k → k < m → ¬attempts timeout (run k)) →
    ∀ i, live i → (run m).voters.high i ≤ max (run n).ballot ((run n).voters.high i)
  execute : ∀ n, start ≤ n → attempts timeout (run n) →
    Effect.install ∈ (votePath (run n).voters live (run n).ballot).1 →
    (run (n+1)).leader = true

variable {run : Nat → Sample} {start timeout : Nat} {live : Node → Prop}

theorem retry (h : Stable run start timeout live) (none : ∀ n, start ≤ n → (run n).leader = false)
    (n : Nat) (hn : start ≤ n) : ∃ m, n ≤ m ∧ attempts timeout (run m) := by
  by_contra absent
  have never (k) (hk : n ≤ k) : ¬attempts timeout (run k) := fun a => absent ⟨k,hk,a⟩
  have age (d : Nat) : d ≤ (run (n+d)).elapsed := by
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have ge : start ≤ n+d := by grind
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
        (h.clock _ ge (never _ (by grind)) (none _ ge)))
  apply never (n+timeout) (by grind)
  simp [attempts,polling,none _ (show start ≤ n+timeout by grind),age timeout]

theorem eventual_election (h : Stable run start timeout live) :
    ∃ n, start ≤ n ∧ (run n).leader = true := by
  classical
  by_contra missing
  have none (n) (ge : start ≤ n) : (run n).leader = false := by
    cases e : (run n).leader
    · rfl
    · exact False.elim (missing ⟨n,ge,e⟩)
  obtain ⟨n,ge,a⟩ := retry h none start le_rfl
  have next := retry h none (n+1) (by grind)
  let m := Nat.find next
  obtain ⟨lt,b⟩ := Nat.find_spec next
  have gap (k) (lo : n < k) (hi : k < m) : ¬attempts timeout (run k) :=
    fun hk => Nat.find_min next hi ⟨lo,hk⟩
  have gm : start ≤ m := le_trans ge (Nat.le_of_lt lt)
  have above (i) (l : live i) := lt_of_le_of_lt
    (le_trans (h.quiet n m ge lt a b gap i l) (h.feedback n m ge lt a b gap i l)) (h.freshBallot m gm)
  exact missing ⟨m+1,by grind,h.execute m gm b (wins (h.bounded m gm) h.quorum (h.ownerLive m gm) above)⟩

end Aeneas.Concurrent.Replica.Driver
