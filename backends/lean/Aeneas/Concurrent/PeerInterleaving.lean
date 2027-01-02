module
public import Aeneas.Concurrent.PeerProof
@[expose] public section
open Aeneas.Std callback
namespace Aeneas.Concurrent.Replica.Peer.Interleaving
open Aeneas.Concurrent.Replica.Stream
set_option maxHeartbeats 1600000

inductive Kind where | prepare | accept | ping deriving DecidableEq

def tag : Kind → U8
  | .prepare => 1#u8
  | .accept => 2#u8
  | .ping => 3#u8

structure Call where
  kind : Kind
  ballot : U64
  body : Bytes
  frame : Bytes
  head : Bytes
  len : Bytes

def Admitted (q : Call) : Prop :=
  peer.decode q.head q.len q.body = .ok (some (tag q.kind,q.ballot)) ∧
  wire.route (tag q.kind) q.ballot true (decide (q.body.val = [])) = .ok true

structure Voter where
  high : U64
  last : U64
  log : Buffer
  contacts : Nat

def image (v : Voter) : Transport.Image := ⟨v.high,v.last,v.log.val⟩
def machine {I : Type} (v : Voter) (io : I) : Machine I :=
  ⟨io,image v,false,v.contacts⟩

abbrev Response := Bool × U64 × U64 × Buffer

def bare (v : Voter) (yes : Bool) : Response :=
  (yes,v.high,v.last,alloc.vec.Vec.new U8)

/-- Independent one-voter specification. A duplicate accept never replaces
the installed bytes, even if the retry offers a different payload. -/
def decideVote (v : Voter) (q : Call) : Voter × Response :=
  match q.kind with
  | .prepare =>
    if v.high < q.ballot then
      ({v with high := q.ballot, contacts := v.contacts+1},true,q.ballot,v.last,v.log)
    else (v,bare v false)
  | .accept =>
    if q.ballot = v.high ∧ v.last < q.ballot then
      let w : Voter := ⟨q.ballot,q.ballot,⟨q.body⟩,v.contacts+1⟩
      (w,bare w true)
    else (v,bare v false)
  | .ping =>
    if q.ballot ≠ 0#u64 ∧ q.ballot = v.high ∧ q.ballot = v.last then
      ({v with contacts := v.contacts+1},bare v true)
    else (v,bare v false)

inductive Action where
  | lock
  | save (high last : U64) (data : Bytes)
  | touch
  | snapshot
  | unlock

def applyAction (v : Voter) : Action → Voter
  | .save h l data => ⟨h,l,if v.last = l then v.log else ⟨data⟩,v.contacts⟩
  | .touch => {v with contacts := v.contacts+1}
  | _ => v

/-- Trace the actual extracted respond function. The read returns the
image available at acquisition, never the image at invocation. -/
def recorder (v : Voter) : peer.Device (List Action) where
  adaptersSourceInst := ⟨fun _ => .fail .panic⟩
  adaptersSocketInst := ⟨⟨fun _ _ => .fail .panic⟩,fun _ => .fail .panic⟩
  read_timeout := fun _ _ => .fail .panic
  write_timeout := fun _ _ => .fail .panic
  nodelay := fun _ _ => .fail .panic
  client := fun _ _ _ _ => .fail .panic
  lock_terms := fun xs => .ok ((v.high,v.last),xs ++ [.lock])
  persist := fun xs h l body => .ok (xs ++ [.save h l body])
  contact := fun xs => .ok (xs ++ [.touch])
  snapshot := fun xs => .ok ((xs.foldl applyAction v).log,xs ++ [.snapshot])
  unlock := fun xs => .ok (xs ++ [.unlock])

def actions (v : Voter) (q : Call) :=
  peer.respond (recorder v) [] (tag q.kind) q.ballot q.body

def middle (v : Voter) (q : Call) : List Action :=
  match q.kind with
  | .prepare => if v.high < q.ballot then
      [.save q.ballot v.last q.body,.touch,.snapshot] else [.save v.high v.last q.body]
  | .accept => if q.ballot = v.high ∧ v.last < q.ballot then
      [.save q.ballot q.ballot q.body,.touch] else [.save v.high v.last q.body]
  | .ping => if q.ballot ≠ 0#u64 ∧ q.ballot = v.high ∧ q.ballot = v.last then
      [.touch] else []

theorem recorded (v : Voter) (q : Call) :
    actions v q = .ok ((decideVote v q).2,Action.lock :: (middle v q ++ [.unlock])) ∧
    (middle v q).foldl applyAction v = (decideVote v q).1 ∧
    .lock ∉ middle v q ∧ .unlock ∉ middle v q := by
  obtain ⟨k,b,body,f,h,n⟩ := q
  cases k <;> simp [actions,peer.respond,recorder,tag,wire.action,decision,answer,
    decideVote,middle,bare] <;> split <;> simp_all [applyAction] <;> grind

variable {I : Type} (net : Net I)

theorem responds (v : Voter) (q : Call) (io : I) :
    peer.respond (device net) (machine v io) (tag q.kind) q.ballot q.body =
      .ok ((decideVote v q).2,machine (decideVote v q).1 io) := by
  obtain ⟨k,b,body,f,h,n⟩ := q
  cases k with
  | prepare =>
    by_cases high : v.high < b
    · have fits : v.log.val.length ≤ Usize.max := by agrind
      have eq : (⟨Slice.from v.log.val fits⟩ : Buffer) = v.log := by
        apply alloc.vec.Vec.ext
        simp [alloc.vec.Vec.val]
      have p := Peer.prepare net (machine v io) rfl b body high fits
      simpa [decideVote,tag,high,machine,image,eq] using p
    · simpa [decideVote,tag,high,machine,image,bare,Transport.op] using
        Peer.refused net (machine v io) rfl b body true high
  | accept =>
    by_cases ok : b = v.high ∧ v.last < b
    · simp only [decideVote,ite_eq_left ok]
      simpa [tag,machine,image,bare,alloc.vec.Vec.val] using
        Peer.accept net (machine v io) rfl b body ok
    · simp only [decideVote,ite_eq_right ok]
      simpa [tag,machine,image,bare,Transport.op] using
        Peer.refused net (machine v io) rfl b body false ok
  | ping =>
    have p := Peer.ping net (machine v io) rfl b body
    simp only [decideVote,tag]
    split
    · rename_i yes
      have h : decide (b ≠ 0#u64 ∧ b = (machine v io).disk.high ∧ b = (machine v io).disk.last) = true :=
        decide_eq_true yes
      rw [p,h,ite_eq_left rfl]
      rfl
    · rename_i no
      have h : decide (b ≠ 0#u64 ∧ b = (machine v io).disk.high ∧ b = (machine v io).disk.last) = false :=
        decide_eq_false no
      rw [p,h,ite_eq_right (by decide)]
      rfl

def send (q : Call) (r : Response) (t : Machine I) : Result (Bool × Machine I) := do
  let (yes,h,l,log) := r
  let hdr ← wire.response (if yes then 1#u8 else 0#u8) h l
    (UScalar.cast .U32 (alloc.vec.Vec.len log))
  let msg ← framing.encode_reply q.frame hdr.to_slice (alloc.vec.Vec.deref log)
  adapters.transmit (device net).adaptersSocketInst t (alloc.vec.Vec.deref msg)

/-- Link the saved reply to the complete extracted peer callback for
arbitrary connection-local input and output schedules. -/
theorem callback (q : Call) (v : Voter) (io : I) (valid : Admitted q) :
    (connection net).peer (machine v io) q.frame q.head q.len q.body =
    send net q (decideVote v q).2 (machine (decideVote v q).1 io) := by
  have p := responds net v q io
  generalize (decideVote v q).2 = r at *
  obtain ⟨yes,h,l,log⟩ := r
  exact Peer.exchange net _ _ _ _ _ _ _ _ yes h l log valid.1 valid.2 p

inductive Slot where
  | fresh
  | waiting (q : Call)
  | ready (q : Call) (before after : Voter) (r : Response)
  | finished

abbrev Table := Nat → Slot

structure Pool where
  live : Voter
  owner : Option (Nat × List Action)
  slots : Table

def start (v : Voter) : Pool := ⟨v,none,fun _ => .fresh⟩

inductive Event where
  | invoke (id : Nat) (q : Call)
  | grant (id : Nat) (q : Call) (r : Response)
  | inside (id : Nat) (a : Action)
  | release (id : Nat)
  | finish (id : Nat) (sent : Bool)

def canSend (p : Pool) (i : Nat) := p.owner.map Prod.fst ≠ some i

/-- Each identifier names a fresh invocation and its private connection.
The owner can be preempted between any two shared effects. Other workers
may arrive and complete old replies, but cannot acquire the same guard. -/
inductive Step (io : Nat → I) : Pool → Event → Pool → Prop where
  | invoke {p i q} (fresh : p.slots i = .fresh) (ok : Admitted q) :
      Step io p (.invoke i q) {p with slots := Function.update p.slots i (.waiting q)}
  | grant {p i q r xs} (wait : p.slots i = .waiting q) (free : p.owner = none)
      (trace : actions p.live q = .ok (r,.lock :: (xs ++ [.unlock]))) :
      Step io p (.grant i q r)
        ⟨p.live,some (i,xs),Function.update p.slots i (.ready q p.live (xs.foldl applyAction p.live) r)⟩
  | inside {p i a xs} (held : p.owner = some (i,a::xs)) :
      Step io p (.inside i a) {p with live := applyAction p.live a, owner := some (i,xs)}
  | release {p i} (held : p.owner = some (i,[])) :
      Step io p (.release i) {p with owner := none}
  | finish {p i q v w r sent t} (ready : p.slots i = .ready q v w r)
      (released : canSend p i)
      (result : send net q r (machine w (io i)) = .ok (sent,t)) :
      Step io p (.finish i sent) {p with slots := Function.update p.slots i .finished}

/-- Linearize at acquisition. Until release, only the owner can access
the shared state. The unapplied suffix represents its outstanding work. -/
def project (p : Pool) : Voter :=
  match p.owner with
  | none => p.live
  | some (_,xs) => xs.foldl applyAction p.live

def Consistent (slots : Table) : Prop :=
  (∀ i q, slots i = .waiting q → Admitted q) ∧
  (∀ i q v w r, slots i = .ready q v w r → Admitted q ∧ decideVote v q = (w,r))

theorem initial (v : Voter) : Consistent (start v).slots := by
  simp [Consistent,start]

theorem trace_eq {v q r xs} (h : actions v q = .ok (r,.lock :: (xs ++ [.unlock]))) :
    decideVote v q = (xs.foldl applyAction v,r) := by
  obtain ⟨eq,fold,_⟩ := recorded v q
  rw [eq] at h
  simp at h
  rw [← h.2,fold,← h.1]

variable {net} {io : Nat → I} {p u : Pool} {e : Event}

theorem preserves (s : Step net io p e u) (inv : Consistent p.slots) : Consistent u.slots := by
  obtain ⟨waiting,ready⟩ := inv
  cases s with
  | inside | release => exact ⟨waiting,ready⟩
  | @invoke i q fresh ok =>
    constructor <;> intro j <;> by_cases h : j = i
    · simp [h,ok]
    · simpa [h] using waiting j
    · simp [h]
    · simpa [h] using ready j
  | @grant i q r xs wait free trace =>
    have good := waiting i q wait
    have eq := trace_eq trace
    constructor <;> intro j <;> by_cases h : j = i
    · simp [h]
    · simpa [h] using waiting j
    · intro q' v w r' he
      simp only [h,Function.update_self,Slot.ready.injEq] at he
      obtain ⟨rfl,rfl,rfl,rfl⟩ := he
      exact ⟨good,eq⟩
    · simpa [h] using ready j
  | @finish i q v w r sent t ready' released result =>
    constructor <;> intro j <;> by_cases h : j = i
    · simp [h]
    · simpa [h] using waiting j
    · simp [h]
    · simpa [h] using ready j

abbrev Abstract := Voter × Table

inductive SerialStep (net : Net I) (io : Nat → I) : Abstract → Event → Abstract → Prop where
  | invoke {v s i q} (fresh : s i = Slot.fresh) (ok : Admitted q) :
      SerialStep net io (v,s) (.invoke i q) (v,Function.update s i (.waiting q))
  | grant {v s i q w r} (wait : s i = Slot.waiting q) (eq : decideVote v q = (w,r)) :
      SerialStep net io (v,s) (.grant i q r) (w,Function.update s i (.ready q v w r))
  | inside {z i a} : SerialStep net io z (.inside i a) z
  | release {z i} : SerialStep net io z (.release i) z
  | finish {current s i q v w r sent t} (ready : s i = Slot.ready q v w r)
      (result : (connection net).peer (machine v (io i)) q.frame q.head q.len q.body =
         .ok (sent,t)) :
      SerialStep net io (current,s) (.finish i sent) (current,Function.update s i .finished)

def view (p : Pool) : Abstract := (project p,p.slots)

theorem refine_step (s : Step net io p e u) (inv : Consistent p.slots) :
    SerialStep net io (view p) e (view u) := by
  cases s with
  | invoke fresh ok => exact .invoke fresh ok
  | grant wait free trace =>
    simp [view,project,free]
    exact .grant wait (trace_eq trace)
  | inside held =>
    simp [view,project,held]
    exact .inside
  | release held =>
    simp [view,project,held]
    exact .release
  | @finish i q v w r sent t ready _ result =>
    obtain ⟨valid,eq⟩ := inv.2 i q v w r ready
    apply SerialStep.finish (t := t) ready
    rw [callback net q v (io i) valid,eq]
    exact result

inductive Path {α : Type} (R : α → Event → α → Prop) : α → List Event → α → Prop where
  | nil {x} : Path R x [] x
  | cons {x y z e es} : R x e y → Path R y es z → Path R x (e::es) z

variable {es : List Event}

theorem arbitrary_prefix (run : Path (Step net io) p es u) (inv : Consistent p.slots) :
    Path (SerialStep net io) (view p) es (view u) ∧ Consistent u.slots := by
  induction run with
  | nil => exact ⟨.nil,inv⟩
  | cons s _ ih =>
    obtain ⟨tail,ok⟩ := ih (preserves s inv)
    exact ⟨.cons (refine_step s inv) tail,ok⟩

def replay (v : Voter) : List Event → Voter
  | [] => v
  | .grant _ q _ :: rest => replay (decideVote v q).1 rest
  | _ :: rest => replay v rest

variable {x y : Abstract}

theorem replay_serial (run : Path (SerialStep net io) x es y) :
    replay x.1 es = y.1 := by
  induction run with
  | nil => rfl
  | cons s _ ih =>
    cases s with
    | grant _ eq => simpa [replay,eq] using ih
    | _ => exact ih


def wins (b : U64) : Event → Nat
  | .grant _ q r => if q.kind = .accept ∧ q.ballot = b ∧ r.1 = true then 1 else 0
  | _ => 0

def available (b : U64) (v : Voter) : Nat := if v.last < b then 1 else 0

theorem consumes (b : U64) (s : SerialStep net io x e y) :
    wins b e + available b y.1 ≤ available b x.1 := by
  cases s with
  | @grant v slots i q w r wait eq =>
    obtain ⟨k,t,body,f,h,n⟩ := q
    cases k <;> simp [decideVote,wins,available,bare] at eq ⊢ <;>
      split at eq <;> simp_all <;> grind
  | _ => simp [wins]

theorem at_most_one (b : U64) (run : Path (SerialStep net io) x es y) :
    (es.map (wins b)).sum ≤ available b x.1 := by
  induction run with
  | nil => simp
  | cons s _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (consumes b s)

theorem end_to_end {v : Voter} (run : Path (Step net io) (start v) es u)
    (free : u.owner = none) :
    Path (SerialStep net io) (view (start v)) es (u.live,u.slots) ∧
    replay v es = u.live ∧ ∀ b, (es.map (wins b)).sum ≤ 1 := by
  have serial := (arbitrary_prefix run (initial v)).1
  refine ⟨by simpa [view,project,free] using serial,?_,?_⟩
  · simpa [view,project,start,free] using replay_serial serial
  · intro b
    exact Nat.le_trans (at_most_one b serial) (by unfold available; split <;> decide)


theorem no_double_lock {i q r} (busy : p.owner ≠ none) :
    ¬ Step net io p (.grant i q r) u := by
  intro s
  cases s with | grant _ free _ => exact busy free

theorem no_early_release {i a xs} (pending : p.owner = some (i,a::xs)) :
    ¬ Step net io p (.release i) u := by
  intro s
  cases s with | release held => simp [pending] at held

theorem no_send_under_guard {i xs sent} (held : p.owner = some (i,xs)) :
    ¬ Step net io p (.finish i sent) u := by
  intro s
  cases s with | finish _ released _ => simp [canSend,held] at released

theorem no_duplicate_finish {i sent} (done : p.slots i = .finished) :
    ¬ Step net io p (.finish i sent) u := by
  intro s
  cases s with | finish ready _ _ => simp [done] at ready

/-- Any later accepted ballot strictly supersedes the stored one. -/
theorem survives (run : Path (SerialStep net io) x es y) :
    (x.1.last = y.1.last ∧ x.1.log = y.1.log) ∨ x.1.last < y.1.last := by
  induction run with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons s _ ih =>
    cases s with
    | @grant v slots i q w r wait eq =>
      obtain ⟨k,t,body,f,h,n⟩ := q
      cases k <;> simp [decideVote] at eq <;> split at eq <;> simp_all <;> grind
    | _ => exact ih

theorem winner {i q r} (run : Path (SerialStep net io) x es y)
    (member : Event.grant i q r ∈ es) (accept : q.kind = .accept) (yes : r.1 = true) :
    (y.1.last = q.ballot ∧ y.1.log.val = q.body.val) ∨ q.ballot < y.1.last := by
  induction run with
  | nil => simp at member
  | cons s tail ih =>
    rcases List.mem_cons.mp member with eq | later
    · subst_vars
      cases s with
      | grant _ vote =>
        have rest := survives tail
        simp [decideVote,accept] at vote
        split at vote <;> simp_all [bare,alloc.vec.Vec.val] <;> grind
    · exact ih later

open Aeneas.Concurrent.Durable

/-- A winning accept that remains current fixes the bytes used by recovery.
The quorum and proposal hypotheses belong to the distributed protocol. -/
theorem recovery {v i q r} (run : Path (Step net io) (start v) es u)
    (free : u.owner = none) (member : Event.grant i q r ∈ es)
    (accept : q.kind = .accept) (yes : r.1 = true) (current : u.live.last = q.ballot)
    (st : State Entry) (proposal : records (st.logs q.ballot) = .ok q.body.val)
    (reach : Reach impl st) (quorum : chosen impl st q.ballot) :
    records (st.logs q.ballot) = .ok u.live.log.val ∧
    Reach Replica.model st ∧ chosen Replica.model st q.ballot ∧
    (st.logs q.ballot).foldl applySpec ({} : World).disk = recover (st.logs q.ballot) ∧
    Corresponds (recover (st.logs q.ballot)) := by
  have h := winner (end_to_end run free).1 member accept yes
  simp [current] at h
  exact ⟨by rw [h,proposal], (verified _ _ _).mp ⟨reach,quorum,rfl⟩⟩


/-- Any waiting thread can take the free mutex. No priority or bound on
the number of contenders is built into the refinement. -/
theorem any_waiter {i q} (wait : p.slots i = .waiting q) (free : p.owner = none) :
    ∃ next, Step net io p (.grant i q (decideVote p.live q).2) next ∧
      Path (Step net io) next
        ((middle p.live q).map (Event.inside i) ++ [.release i])
        ⟨(decideVote p.live q).1,none,
          Function.update p.slots i (.ready q p.live (decideVote p.live q).1 (decideVote p.live q).2)⟩ := by
  have drain (v : Voter) (slots : Table) (xs : List Action) :
      Path (Step net io) ⟨v,some (i,xs),slots⟩
        (xs.map (Event.inside i) ++ [.release i])
        ⟨xs.foldl applyAction v,none,slots⟩ := by
    induction xs generalizing v with
    | nil => exact .cons (.release rfl) .nil
    | cons a xs ih => exact .cons (.inside rfl) (ih (applyAction v a))
  obtain ⟨trace,fold,_⟩ := recorded p.live q
  refine ⟨_,.grant wait free trace,?_⟩
  rw [← fold]
  exact drain _ _ _

/-- A released callback can complete while an unrelated owner holds
the mutex, even if the original vote has since been superseded. -/
theorem delayed_reply {i q v w r sent t} (inv : Consistent p.slots)
    (ready : p.slots i = .ready q v w r) (released : canSend p i)
    (result : (connection net).peer (machine v (io i)) q.frame q.head q.len q.body =
      .ok (sent,t)) :
    Step net io p (.finish i sent) {p with slots := Function.update p.slots i .finished} := by
  obtain ⟨valid,eq⟩ := inv.2 i q v w r ready
  rw [callback net q v (io i) valid,eq] at result
  exact .finish ready released result


end Aeneas.Concurrent.Replica.Peer.Interleaving
