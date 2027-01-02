module
public import Aeneas.Concurrent.Callback
public import Aeneas.Concurrent.IngressProof
@[expose] public section
open Aeneas.Std callback Aeneas.Concurrent.Durable
namespace Aeneas.Concurrent.Replica.Peer
open Aeneas.Concurrent.Replica.Stream Transport

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem decision (p : Bool) (b h l : U64) :
    callback.advance p b h l = .ok (answer p b h l) :=
  advance_eq p b h l

theorem parts9 (a : Std.Array U8 9#usize) :
    Std.Array.make 9#usize [a.val[0]'(by simp), a.val[1]'(by simp), a.val[2]'(by simp), a.val[3]'(by simp), a.val[4]'(by simp), a.val[5]'(by simp), a.val[6]'(by simp), a.val[7]'(by simp), a.val[8]'(by simp)] = a := by
  apply Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by grind
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem decoded (h len body : Bytes) (head : Std.Array U8 9#usize) (width : Std.Array U8 4#usize)
    (hh : h.val = head.val) (hw : len.val = width.val) {op b n}
    (req : wire.unrequest head = .ok (op,b)) (decl : wire.unlength width = .ok n)
    (payload : framing.payload body n = .ok true)
    (legal : n.val ≤ 1900544 ∧ n.val % 29 = 0)
    (tags : peer.tags body = .ok true) :
    peer.decode h len body = .ok (some (op,b)) := by
  simp [peer.decode,Slice.index_usize,hh,hw,parts9,Wire.parts4,req,decl,payload,
    (Wire.aligned n).mpr legal,tags]

theorem malformed (h len body : Bytes) (head : Std.Array U8 9#usize) (width : Std.Array U8 4#usize)
    (hh : h.val = head.val) (hw : len.val = width.val) {op b n}
    (req : wire.unrequest head = .ok (op,b)) (decl : wire.unlength width = .ok n)
    (bad : framing.payload body n = .ok false ∨
      (framing.payload body n = .ok true ∧ (wire.size_ok n = .ok false ∨
        (wire.size_ok n = .ok true ∧ peer.tags body = .ok false)))) :
    peer.decode h len body = .ok none := by
  rcases bad with mismatch | ⟨right,wrong | ⟨size,tag⟩⟩ <;>
    simp [peer.decode,Slice.index_usize,parts9,Wire.parts4, *]

theorem invalid_tag (x : Bytes) (long : 29 ≤ x.val.length) (tag : U8)
    (at4 : x.val[4]? = some tag) (bad : 2 < tag.val) :
    peer.tags x = .ok false := by
  have ne : x.val ≠ [] := by intro e; simp [e] at long
  unfold peer.tags peer.tags_loop
  rw [loop]
  simp [peer.tags_loop.body,core.slice.Slice.is_empty,ne,not_lt.mpr long,
    Slice.index_usize,at4,bad]

theorem record_tag (e : Entry) : ∃ xs, record e = .ok xs ∧ xs.length = 29 ∧
    ∃ tag : U8, xs[4]? = some tag ∧ tag ≤ 2#u8 := by
  obtain ⟨key,cmd⟩ := e
  cases cmd <;> simp [record,wire.job,wire.times,lift,Array.index_usize]

theorem tags_ok (es : List Entry) (body : Bytes) (enc : records es = .ok body.val) :
    peer.tags body = .ok true := by
  induction es generalizing body with
  | nil =>
    have e : body.val = [] := by simpa [records] using enc.symm
    unfold peer.tags peer.tags_loop
    rw [loop]
    simp [peer.tags_loop.body,core.slice.Slice.is_empty,e]
  | cons e es ih =>
    obtain ⟨xs,he,w,tag,at4,ok⟩ := record_tag e
    obtain ⟨ys,rest,_⟩ := records_width es
    have bytes : body.val = xs ++ ys := by simpa [records,he,rest] using enc.symm
    obtain ⟨a,b,cut,tail⟩ : ∃ a b : Bytes, core.slice.Slice.split_at body 29#usize = .ok (a,b) ∧ b.val = ys := by
      have drop : (xs ++ ys).drop 29 = ys := by rw [← w,List.drop_left]
      simp [core.slice.Slice.split_at,bytes,w,List.splitAt_eq,drop]
    have step := ih b (by rw [tail,rest])
    have get : Slice.index_usize body 4#usize = .ok tag := by
      have h : 4 < xs.length := by grind
      simp [Slice.index_usize,bytes,List.getElem?_append_left h,at4]
    have small : ¬ 2 < tag.val := by agrind
    unfold peer.tags peer.tags_loop at *
    rw [loop]
    simp [peer.tags_loop.body,core.slice.Slice.is_empty,get,small,cut,bytes,w]
    simpa [peer.tags_loop.body] using step

/-- Only transport operations are parameters. The harness interprets
individual mutex, storage and clock operations on the voter image. -/
structure Net (I : Type) where
  source : adapters.Source I
  socket : adapters.Socket I
  readTimeout : I → U64 → Result (Bool × I)
  writeTimeout : I → U64 → Result (Bool × I)
  nodelay : I → Bool → Result (Bool × I)
  client : I → U8 → U32 → U32 → Result (Bool × I)

structure Machine (I : Type) where
  io : I
  disk : Image
  held : Bool
  contacts : Nat

variable {I : Type} (net : Net I)
def liftIO {α : Type} (s : Machine I) (r : Result (α × I)) : Result (α × Machine I) := do
  if s.held then .fail .panic else
    let (x,i) ← r
    .ok (x,{s with io := i})

def device : peer.Device (Machine I) where
  adaptersSourceInst := ⟨fun s => liftIO s (net.source.get s.io)⟩
  adaptersSocketInst := ⟨⟨fun s bytes => liftIO s (net.socket.SinkInst.put s.io bytes)⟩,
    fun s => liftIO s (net.socket.close_write s.io)⟩
  read_timeout := fun s ms => liftIO s (net.readTimeout s.io ms)
  write_timeout := fun s ms => liftIO s (net.writeTimeout s.io ms)
  nodelay := fun s b => liftIO s (net.nodelay s.io b)
  client := fun s op k v => liftIO s (net.client s.io op k v)
  lock_terms := fun s => if s.held then .fail .panic else
    .ok ((s.disk.high,s.disk.last),{s with held := true})
  persist := fun s h l log => do
    if s.held then
      let r ← Transport.save s.disk log.val h l
      match r with
      | some img => .ok {s with disk := img}
      | none => .fail .panic
    else .fail .panic
  contact := fun s => if s.held then .ok {s with contacts := s.contacts+1} else .fail .panic
  snapshot := fun s => if s.held then
    if h : s.disk.log.length ≤ Usize.max then .ok (⟨Slice.from s.disk.log h⟩,s) else .fail .panic
    else .fail .panic
  unlock := fun s => if s.held then .ok {s with held := false} else .fail .panic

abbrev connection := peer.Session.Insts.CallbackServerConnection (device net)

theorem accept (s : Machine I) (free : s.held = false) (b : U64) (log : Bytes)
    (allowed : model.allow false b s.disk.high s.disk.last) :
    peer.respond (device net) s 2#u8 b log =
      .ok ((true,b,b,alloc.vec.Vec.new U8),{s with disk := ⟨b,b,log.val⟩,contacts := s.contacts+1}) := by
  change b = s.disk.high ∧ s.disk.last < b at allowed
  obtain ⟨rfl,lt⟩ := allowed
  have low : s.disk.last.val < s.disk.high.val := lt
  have diff := lt.ne
  simp [peer.respond,device,free,wire.action,decision,answer,low,diff,Transport.durable]

theorem prepare (s : Machine I) (free : s.held = false) (b : U64) (log : Bytes)
    (higher : s.disk.high.val < b.val) (fits : s.disk.log.length ≤ Usize.max) :
    peer.respond (device net) s 1#u8 b log =
      .ok ((true,b,s.disk.last,⟨Slice.from s.disk.log fits⟩),
        {s with disk := {s.disk with high := b},contacts := s.contacts+1}) := by
  simp [peer.respond,device,free,wire.action,decision,answer,higher,Transport.durable,fits]

theorem ping (s : Machine I) (free : s.held = false) (b : U64) (log : Bytes) :
    let ok := decide (b ≠ 0#u64 ∧ b = s.disk.high ∧ b = s.disk.last)
    peer.respond (device net) s 3#u8 b log =
      .ok ((ok,s.disk.high,s.disk.last,alloc.vec.Vec.new U8),
        if ok then {s with contacts := s.contacts+1} else s) := by
  simp [peer.respond,device,free,Transport.classified]
  split <;> simp_all
  rw [← free]

theorem refused (s : Machine I) (free : s.held = false) (b : U64) (log : Bytes)
    (p : Bool) (no : ¬model.allow p b s.disk.high s.disk.last) :
    peer.respond (device net) s (Transport.op p) b log =
      .ok ((false,s.disk.high,s.disk.last,alloc.vec.Vec.new U8),s) := by
  have denied : answer p b s.disk.high s.disk.last = (s.disk.high,s.disk.last,false) := by
    cases p <;> simp [model,answer] at no ⊢ <;> grind
  have same : ({s with held := false} : Machine I) = s := by rw [← free]
  cases p <;> simp [peer.respond,device,free,wire.action,decision,Transport.op,
    denied,Transport.durable,same]

theorem ignored (s : Machine I) (frame h n log : Bytes)
    (bad : peer.decode h n log = .ok none) :
    (connection net).peer s frame h n log = .ok (false,s) := by
  simp [peer.Session.Insts.CallbackServerConnection.peer,bad]

theorem blocked (s : Machine I) (frame h n log : Bytes) (op : U8) (b : U64)
    (dec : peer.decode h n log = .ok (some (op,b)))
    (no : wire.route op b true (decide (log.val = [])) = .ok false) :
    (connection net).peer s frame h n log = .ok (false,s) := by
  simp [peer.Session.Insts.CallbackServerConnection.peer,dec,peer.handle_rpc,
    peer.admitted,core.slice.Slice.is_empty,no]

-- Keep the codec abstract during callback composition. Its byte-level
-- specification is checked independently in WireProof.
attribute [local irreducible] wire.response

/-- For every admitted request the wire bytes use the result of the
extracted decision, including rejection, prepare snapshots and pongs. -/
theorem exchange (s t : Machine I) (frame h len body : Bytes) (op : U8) (b : U64)
    (yes : Bool) (high last : U64) (log : Buffer)
    (dec : peer.decode h len body = .ok (some (op,b)))
    (gate : wire.route op b true (decide (body.val = [])) = .ok true)
    (result : peer.respond (device net) s op b body = .ok ((yes,high,last,log),t)) :
    (connection net).peer s frame h len body = (do
      let hdr ← wire.response (if yes then 1#u8 else 0#u8) high last
        (UScalar.cast .U32 (alloc.vec.Vec.len log))
      let msg ← framing.encode_reply frame hdr.to_slice (alloc.vec.Vec.deref log)
      adapters.transmit (device net).adaptersSocketInst t (alloc.vec.Vec.deref msg)) := by
  cases yes <;> simp [peer.Session.Insts.CallbackServerConnection.peer,dec,peer.handle_rpc,
    peer.admitted,core.slice.Slice.is_empty,gate,peer.process_vote,result,
    peer.send_reply,core.option.Option.take,lift]
  all_goals
    congr 1
    funext hdr
    congr 1
    funext out
    apply Eq.trans _ (Aeneas.Std.bind_pure _)
    congr 1
    funext ⟨ok,u⟩
    simp

def installed (s : Machine I) (img : Image) : Machine I :=
  {s with disk := img, contacts := s.contacts+1}

/-- Expected accept reply, built from the model's durable image and answer. -/
def reply (s : Machine I) (frame : Bytes) :
    Option (Image × Answer) → Result (Bool × Machine I)
  | some (img,h,l,true) => do
    let header ← wire.response 1#u8 h l 0#u32
    let out ← framing.encode_reply frame header.to_slice empty
    adapters.transmit (device net).adaptersSocketInst (installed s img) (alloc.vec.Vec.deref out)
  | _ => .ok (false,s)

theorem callback_eq (s : Machine I) (free : s.held = false) (frame h len body : Bytes)
    (b : U64) (positive : b ≠ 0#u64)
    (dec : peer.decode h len body = .ok (some (2#u8,b)))
    (allowed : model.allow false b s.disk.high s.disk.last) :
    (connection net).peer s frame h len body =
      reply net s frame (some (⟨b,b,body.val⟩,b,b,true)) := by
  have gate : wire.route 2#u8 b true (decide (body.val = [])) = .ok true := by
    rw [Wire.admission]
    simp [positive]
  rw [exchange net s _ frame h len body 2#u8 b _ _ _ _ dec gate (accept net s free b body allowed)]
  simp [reply,installed,empty]
  congr 1
  apply congrArg (wire.response 1#u8 b b)
  apply UScalar.eq_of_val_eq
  simp

theorem handles (s : Machine I) (free : s.held = false) (frame body : Bytes)
    (es : List Entry) (enc : records es = .ok body.val)
    (b : U64) (n : U32) (legal : n.val ≤ 1900544 ∧ n.val % 29 = 0)
    (positive : b ≠ 0#u64) (allowed : model.allow false b s.disk.high s.disk.last) :
    Ingress.Handles (connection net) s frame body s.disk b n (reply net s frame) := by
  intro h len data head width hh hw req decl same payload
  have eq : data = body := by simp [Slice.eq_iff,same]
  subst data
  have dec := decoded h len body head width hh hw req decl payload legal (tags_ok es body enc)
  rw [callback_eq net s free frame h len body b positive dec allowed,
    Transport.installed_log false b s.disk body.val positive (by simp) allowed]
  simp

/-- The live extracted implementation supplies the peer callback. The
argument list has no transaction or handler refinement assumption. -/
theorem native_end_to_end {L T : Type} (a : ingress.server.Acceptor L T) {l l' xs} (accepted : Ingress.Accepts a l xs l')
    (start : T → Machine I) (socket : T) (member : some socket ∈ xs)
    {t : Machine I} {identity v} (trace : Ingress.Session (connection net) identity (start socket) (some v) t)
    (free : t.held = false) (b : U64) (n : U32) (st : State Entry) (disk : Disk)
    (head : Std.Array U8 9#usize) (width : Std.Array U8 4#usize)
    (header : wire.request 2#u8 b = .ok head) (length : wire.length n = .ok width)
    (body : Bytes) (frame : v.val = head.val ++ identity.val ++ width.val ++ body.val)
    (sizeEq : body.val.length = n.val) (legal : n.val ≤ 1900544 ∧ n.val % 29 = 0)
    (proposal : records (st.logs b) = .ok body.val)
    (positive : b ≠ 0#u64) (allowed : model.allow false b t.disk.high t.disk.last) :
    (∃ sockets, Ingress.run a xs.length ⟨l,none⟩ = .ok (sockets,⟨l',none⟩) ∧ socket ∈ sockets) ∧
    ingress.server.serve (connection net) (start socket) identity = (do
      let payload ← records (st.logs b)
      reply net t (alloc.vec.Vec.deref v) (some (⟨b,b,payload⟩,b,b,true))) ∧
    ((Reach (Transport.tcpRules t.disk.log body.val n) st ∧
      chosen (Transport.tcpRules t.disk.log body.val n) st b ∧
      ∃ es, Transport.logRound (st.logs b) = .ok es ∧ recover es = disk) ↔
     (Reach Replica.model st ∧ chosen Replica.model st b ∧
      (st.logs b).foldl applySpec ({} : World).disk = disk ∧ Corresponds disk)) := by
  exact Ingress.server_end_to_end a (connection net) accepted start socket member trace
    t.disk b n st disk head width header length body frame sizeEq legal proposal positive allowed
    (handles net t free _ body (st.logs b) proposal b n legal positive allowed)

/-- Socket failures change only the I/O state, never the persisted vote. -/
theorem writes (s : Machine I) (free : s.held = false) {i j x ok out}
    (trace : Adapter.Transfer net.socket.SinkInst i x ok j out) :
    Adapter.Transfer (device net).adaptersSocketInst.SinkInst {s with io := i}
      x ok {s with io := j} out := by
  induction trace with
  | empty h => exact .empty h
  | retry ne call _ ih =>
    exact .retry ne (by simp [device,liftIO,free,call]) ih
  | failed ne call => exact .failed ne (by simp [device,liftIO,free,call])
  | stalled ne call bad => exact .stalled ne (by simp [device,liftIO,free,call]) bad
  | wrote ne call pos bound suffix _ ih =>
    exact .wrote ne (by simp [device,liftIO,free,call]) pos bound suffix ih

theorem reply_io (s : Machine I) (free : s.held = false) (img : Image) (b : U64)
    (frame : Bytes) (head : Std.Array U8 21#usize)
    (header : wire.response 1#u8 b b 0#u32 = .ok head)
    (room : frame.val.length + 21 ≤ Usize.max)
    {x : Bytes} (msg : x.val = frame.val ++ head.val)
    {ok i out sent j} (write : Adapter.Transfer net.socket.SinkInst s.io x ok i out)
    (close : (if ok then net.socket.close_write i else .ok (false,i)) = .ok (sent,j)) :
    reply net s frame (some (img,b,b,true)) = .ok (sent,{installed s img with io := j}) ∧
      out <+: frame.val ++ head.val ∧ (sent → out = frame.val ++ head.val) := by
  have enc := Stream.encode_reply frame head.to_slice empty (by simpa [empty,alloc.vec.Vec.deref] using room)
  obtain ⟨v,eq,bytes⟩ := show ∃ v, framing.encode_reply frame head.to_slice empty = .ok v ∧
      v.val = frame.val ++ head.val from by
    cases e : framing.encode_reply frame head.to_slice empty <;> simp_all [WP.spec_vis,empty,alloc.vec.Vec.deref]
  have same : alloc.vec.Vec.deref v = x := by simp [Slice.eq_iff,alloc.vec.Vec.deref,bytes,msg]
  have tr := writes net (installed s img) free write
  obtain ⟨tx,pref,all⟩ := Adapter.transmit_result (device net).adaptersSocketInst tr
  rw [← msg]
  refine ⟨?_,pref,?_⟩
  · cases ok <;> simp [reply,header,eq,same,installed] at tx close ⊢
    · obtain ⟨rfl,rfl⟩ := close
      exact tx
    · rw [tx]
      simp [device,liftIO,free,close]
  · intro done
    apply all
    cases ok <;> simp_all

end Aeneas.Concurrent.Replica.Peer
