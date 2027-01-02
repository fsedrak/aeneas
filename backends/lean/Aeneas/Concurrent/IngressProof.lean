module
public import Aeneas.Concurrent.Ingress
public import Aeneas.Concurrent.AdapterProof
@[expose] public section
open Aeneas.Std ingress
namespace Aeneas.Concurrent.Replica.Ingress
open Aeneas.Concurrent.Replica.Stream extracted_replica
set_option maxHeartbeats 2000000

variable {L T C : Type} (a : server.Acceptor L T)

/-- Execute a single back edge using the extracted control path and both
extracted effect bodies. Record the socket handed to the worker. -/
def poll (l : server.Listener L T) : Result (Option T × server.Listener L T) := do
  let (ok,next) ← server.receive_tcp a l
  let path := Driver.path (fun _ => ok) listen_loop
  if .dispatch ∈ path.1 then
    let final ← server.dispatch a next
    .ok (next.pending,final)
  else .ok (none,next)

def run : Nat → server.Listener L T → Result (List T × server.Listener L T)
  | 0, l => .ok ([],l)
  | n+1,l => do
    let (x,m) ← poll a l
    let (xs,t) ← run n m
    .ok (x.toList ++ xs,t)

inductive Accepts : L → List (Option T) → L → Prop where
  | nil (s) : Accepts s [] s
  | failed {s t u xs} (err : a.accept s = .ok (none,t))
      (rest : Accepts t xs u) : Accepts s (none::xs) u
  | socket {s t u w x xs} (ok : a.accept s = .ok (some x,t))
      (spawn : a.spawn t x = .ok u) (rest : Accepts u xs w) :
      Accepts s (some x::xs) w

theorem listener {s t xs} (h : Accepts a s xs t) :
    run a xs.length ⟨s,none⟩ = .ok (xs.filterMap id,⟨t,none⟩) := by
  induction h with
  | nil => rfl
  | failed err _ ih =>
    simp [run,poll,server.receive_tcp,err,core.option.Option.is_some,Driver.tcp,ih]
  | socket ok spawn _ ih =>
    simp [run,poll,server.receive_tcp,ok,core.option.Option.is_some,Driver.tcp,
      server.dispatch,core.option.Option.take,spawn,ih]

variable (c : server.Connection C)

theorem client_route (s : C) (x identity : Bytes) (op : U8) (key value : U32)
    (packet : Std.Array U8 9#usize) (enc : wire.client op key value = .ok packet)
    (bytes : x.val = packet.val) :
    server.route c s x identity =
      if op < 10#u8 then .ok (false,s) else if op > 12#u8 then .ok (false,s)
      else c.client s op key value := by
  have dec := Wire.client_roundtrip op key value
  simp [enc] at dec
  simp [wire.client,Array.index_usize,lift] at enc
  subst packet
  simp [server.route,framing.client,Slice.index_usize,bytes,Slice.len,Array.make] at dec ⊢
  simp [dec]

private theorem witness {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all [WP.spec_vis]

theorem peer_route (s : C) (x identity : Bytes) (other : x.val.length ≠ 9) :
    server.route c s x identity = (do
      let r ← framing.request x identity
      match r with
      | none => .ok (false,s)
      | some t => let (h,n,b) := t; c.peer s x h n b) := by
  simp [server.route,framing.client,other]
  obtain ⟨r,hr,_⟩ := witness (request_sound x identity)
  cases r <;> simp [hr]

/-- A peer without the configured membership and exact field widths
cannot reach the peer callback. -/
theorem reject_peer (s : C) (x identity : Bytes) (other : x.val.length ≠ 9)
    (bad : ∀ h n b : Bytes, h.val.length = 9 → n.val.length = 4 →
      x.val ≠ h.val ++ identity.val ++ n.val ++ b.val) :
    server.route c s x identity = .ok (false,s) := by
  obtain ⟨r,eq,sound⟩ := witness (request_sound x identity)
  rw [peer_route c s x identity other,eq]
  rcases r with _ | ⟨h,n,b⟩
  · simp
  · obtain ⟨hh,hn,same⟩ := sound h n b rfl
    exact False.elim (bad h n b hh hn same)

inductive Reads (limit : Usize) : C → List U8 → Option Buffer → C → Prop where
  | eof {s t} (read : Adapter.Read c.adaptersSourceInst s .Eof t) (v : Buffer) :
      Reads limit s v.val (some v) t
  | failure {s t xs} (read : Adapter.Read c.adaptersSourceInst s .Failed t) :
      Reads limit s xs none t
  | overflow {s t b xs} (read : Adapter.Read c.adaptersSourceInst s (.Chunk b) t)
      (large : limit.val < List.length xs + b.val.length) : Reads limit s xs none t
  | chunk {s t u b xs r} (read : Adapter.Read c.adaptersSourceInst s (.Chunk b) t)
      (fits : List.length xs + b.val.length ≤ limit.val)
      (rest : Reads limit t (xs ++ b.val) r u) : Reads limit s xs r u

def finish (s : C) (identity : Bytes) (r : Option Buffer) : Result (Bool × C) :=
  match r with
  | none => .ok (false,s)
  | some v => server.route c s (alloc.vec.Vec.deref v) identity

theorem drain_eq {limit s t xs r} (trace : Reads c limit s xs r t)
    (identity : Bytes) (v : Buffer) (eq : v.val = xs) :
    server.drain_loop c s identity limit v = finish c t identity r := by
  induction trace generalizing v with
  | eof read buf =>
    have same := alloc.vec.Vec.ext v buf eq
    unfold server.drain_loop
    rw [loop]
    simp [server.drain_loop.body,Adapter.read_result read,same,finish]
    apply Eq.trans _ (Aeneas.Std.bind_pure _)
    congr 1
    funext ⟨b,t⟩
    simp
  | failure read =>
    unfold server.drain_loop
    rw [loop]
    simp [server.drain_loop.body,Adapter.read_result read,finish]
  | @overflow s t b xs read large =>
    obtain ⟨⟨ok,out⟩,feed,no,_⟩ := witness
      (Stream.overflow v (alloc.vec.Vec.deref b) limit (by simpa [eq,alloc.vec.Vec.deref] using large))
    unfold server.drain_loop
    rw [loop]
    simp [server.drain_loop.body,Adapter.read_result read,feed,no,finish]
  | @chunk s t u b xs r read fits _ ih =>
    obtain ⟨⟨ok,out⟩,feed,yes,bytes⟩ := witness
      (Stream.feeding v (alloc.vec.Vec.deref b) limit (by simpa [eq,alloc.vec.Vec.deref] using fits))
    have recEq := ih out (by simpa [alloc.vec.Vec.deref,eq] using bytes)
    unfold server.drain_loop at *
    rw [loop]
    simp [server.drain_loop.body,Adapter.read_result read,feed,yes]
    simpa [server.drain_loop.body] using recEq

theorem capacity (identity : Bytes) (limit : Usize)
    (size : limit.val = 13 + identity.val.length + 65536 * 29) :
    (1900557#usize + Slice.len identity : Result Usize) = .ok limit := by
  have bound : (1900557#usize).val + (Slice.len identity).val ≤ UScalar.max .Usize := by
    have h := limit.hBounds
    simp at h ⊢
    grind
  obtain ⟨n,eq,val⟩ := witness (UScalar.add_spec bound)
  have same : n = limit := by
    apply UScalar.eq_of_val_eq
    simp at val
    grind
  rw [eq,same]

inductive Session (identity : Bytes) : C → Option Buffer → C → Prop where
  | readFail {s t} (rd : c.read_timeout s 200#u64 = .ok (false,t)) : Session identity s none t
  | writeFail {s t u} (rd : c.read_timeout s 200#u64 = .ok (true,t))
      (wr : c.write_timeout t 200#u64 = .ok (false,u)) : Session identity s none u
  | delayFail {s t u w} (rd : c.read_timeout s 200#u64 = .ok (true,t))
      (wr : c.write_timeout t 200#u64 = .ok (true,u))
      (nd : c.nodelay u true = .ok (false,w)) : Session identity s none w
  | ready {s t u w z r} {limit : Usize} (rd : c.read_timeout s 200#u64 = .ok (true,t))
      (wr : c.write_timeout t 200#u64 = .ok (true,u))
      (nd : c.nodelay u true = .ok (true,w))
      (size : limit.val = 13 + identity.val.length + 65536 * 29)
      (io : Reads c limit w [] r z) : Session identity s r z

theorem serve_eq {s t identity r} (trace : Session c identity s r t) :
    server.serve c s identity = finish c t identity r := by
  cases trace with
  | readFail rd => simp [server.serve,rd,finish]
  | writeFail rd wr => simp [server.serve,rd,wr,finish]
  | delayFail rd wr nd => simp [server.serve,rd,wr,nd,finish]
  | ready rd wr nd size io =>
    simp [server.serve,rd,wr,nd,capacity identity _ size,server.drain]
    exact drain_eq c io identity (alloc.vec.Vec.new U8) (by simp)

theorem failed {s t identity} (h : Session c identity s none t) :
    server.serve c s identity = .ok (false,t) := serve_eq c h

theorem enqueue {s t identity v} (h : Session c identity s (some v) t)
    (op : U8) (key value : U32) (packet : Std.Array U8 9#usize)
    (enc : wire.client op key value = .ok packet) (bytes : v.val = packet.val)
    (lo : 10#u8 ≤ op) (hi : op ≤ 12#u8) :
    server.serve c s identity = c.client t op key value := by
  rw [serve_eq c h]
  simp only [finish]
  rw [client_route c t (alloc.vec.Vec.deref v) identity op key value packet enc (by simpa [alloc.vec.Vec.deref] using bytes)]
  simp [not_lt.mpr lo,not_lt.mpr hi]

open Aeneas.Concurrent.Durable

/-- Interface of the validated peer callback at a legal accept request.
The post-vote continuation can still report a failed reply. -/
def Handles (t : C) (frame expected : Bytes) (old : Transport.Image) (b : U64)
    (n : U32) (post : Option (Transport.Image × Answer) → Result (Bool × C)) : Prop :=
  ∀ (h len body : Bytes) (head : Std.Array U8 9#usize) (width : Std.Array U8 4#usize),
    h.val = head.val → len.val = width.val →
    wire.unrequest head = .ok (2#u8,b) → wire.unlength width = .ok n →
    body.val = expected.val → framing.payload body n = .ok true →
    c.peer t frame h len body = (do
      let r ← Transport.transaction false b old body.val true
      post r)

/-- Any dispatched session may run independently of later accepts. The
socket selected here is the same one used throughout the handler. -/
theorem server_end_to_end {l l' xs} (accepted : Accepts a l xs l')
    (start : T → C) (socket : T) (member : some socket ∈ xs)
    {t identity v} (trace : Session c identity (start socket) (some v) t)
    (old : Transport.Image) (b : U64) (n : U32) (st : State Entry) (disk : Disk)
    (head : Std.Array U8 9#usize) (width : Std.Array U8 4#usize)
    (header : wire.request 2#u8 b = .ok head) (length : wire.length n = .ok width)
    (body : Bytes) (frame : v.val = head.val ++ identity.val ++ width.val ++ body.val)
    (sizeEq : body.val.length = n.val) (legal : n.val ≤ 1900544 ∧ n.val % 29 = 0)
    (proposal : records (st.logs b) = .ok body.val)
    (positive : b ≠ 0#u64) (allowed : model.allow false b old.high old.last)
    {post} (handler : Handles c t (alloc.vec.Vec.deref v) body old b n post) :
    (∃ sockets, run a xs.length ⟨l,none⟩ = .ok (sockets,⟨l',none⟩) ∧ socket ∈ sockets) ∧
    server.serve c (start socket) identity = (do
      let payload ← records (st.logs b)
      post (some (⟨b,b,payload⟩,b,b,true))) ∧
    ((Reach (Transport.tcpRules old.log body.val n) st ∧
      chosen (Transport.tcpRules old.log body.val n) st b ∧
      ∃ es, Transport.logRound (st.logs b) = .ok es ∧ recover es = disk) ↔
     (Reach Replica.model st ∧ chosen Replica.model st b ∧
      (st.logs b).foldl applySpec ({} : World).disk = disk ∧ Corresponds disk)) := by
  refine ⟨⟨_,listener a accepted,List.mem_filterMap.mpr ⟨_,member,rfl⟩⟩,?_,
    Transport.tcp_verified _ _ _ legal _ _ _⟩
  let x := alloc.vec.Vec.deref v
  have bytes : x.val = head.val ++ identity.val ++ width.val ++ body.val := by
    simpa [x,alloc.vec.Vec.deref] using frame
  have other : x.val.length ≠ 9 := by simp [bytes]
  obtain ⟨r,hr,split⟩ := witness (request_complete x identity head.val width.val body.val
    bytes (by simp) (by simp))
  rcases r with _ | ⟨h,m,z⟩
  · contradiction
  simp at split
  have hd := Wire.request_roundtrip 2#u8 b
  have sz := Wire.length_roundtrip n
  rw [header] at hd
  rw [length] at sz
  have reply := handler h m z head width split.1 split.2.1 (by simpa using hd)
    (by simpa using sz) split.2.2 ((size z n).mpr (by rw [split.2.2,sizeEq]))
  rw [serve_eq c trace]
  change server.route c t x identity = _
  rw [peer_route c _ _ _ other]
  simp [hr,proposal]
  rw [reply,split.2.2,Transport.installed_log false b old body.val positive (by simp) allowed]
  simp

end Aeneas.Concurrent.Replica.Ingress
