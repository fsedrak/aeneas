module
public import Aeneas.Concurrent.Adapters
public import Aeneas.Concurrent.ReplicaStream
@[expose] public section
open Aeneas.Std Aeneas.Std.WP
namespace Aeneas.Concurrent.Replica.Adapter
open Aeneas.Concurrent.Replica.Stream adapters

variable {S : Type} (sink : Sink S)

theorem start (s : S) (x : Bytes) (h : x.val = []) :
    write_all sink s x = .ok (true,s) := by
  unfold write_all write_all_loop
  rw [loop]
  simp [write_all_loop.body,core.slice.Slice.is_empty,h]

theorem progress (s t : S) (x : Bytes) (n : Usize)
    (event : sink.put s x = .ok (.Wrote n,t)) (pos : n ≠ 0#usize)
    (ok : n.val ≤ x.val.length) (ne : x.val ≠ []) :
    ∃ y : Bytes, y.val = x.val.drop n.val ∧ write_all sink s x = write_all sink t y := by
  unfold write_all write_all_loop
  rw [loop]
  simp [write_all_loop.body,core.slice.Slice.is_empty,ne,event,pos,not_lt.mpr ok,
    core.slice.Slice.split_at,ok,List.splitAt_eq]
  refine ⟨_,?_,rfl⟩
  simp

/-- A finite sequence of primitive writes. Only the acknowledged prefix is emitted.
The device state may include errors, offsets or the remaining input schedule. -/
inductive Transfer : S → Bytes → Bool → S → List U8 → Prop where
  | empty {s x} (h : x.val = []) : Transfer s x true s []
  | retry {s t u x ok out} (ne : x.val ≠ []) (call : sink.put s x = .ok (.Interrupted,t))
      (rest : Transfer t x ok u out) : Transfer s x ok u out
  | failed {s t x} (ne : x.val ≠ []) (call : sink.put s x = .ok (.Failed,t)) :
      Transfer s x false t []
  | stalled {s t x n} (ne : x.val ≠ []) (call : sink.put s x = .ok (.Wrote n,t))
      (bad : n = 0#usize ∨ x.val.length < n.val) : Transfer s x false t []
  | wrote {s t u x y n ok out} (ne : x.val ≠ []) (call : sink.put s x = .ok (.Wrote n,t))
      (pos : n ≠ 0#usize) (bound : n.val ≤ x.val.length) (suffix : y.val = x.val.drop n.val)
      (rest : Transfer t y ok u out) : Transfer s x ok u (x.val.take n.val ++ out)

theorem transfer {s t : S} {x : Bytes} {ok : Bool} {out : List U8}
    (trace : Transfer sink s x ok t out) :
    write_all sink s x = .ok (ok,t) ∧ out <+: x.val ∧ (ok → out = x.val) := by
  induction trace with
  | empty h => exact ⟨start _ _ _ h,by simp,by simp [h]⟩
  | retry ne call _ ih =>
    refine ⟨?_,ih.2⟩
    rw [← ih.1]
    unfold write_all write_all_loop
    rw [loop]
    simp [write_all_loop.body,core.slice.Slice.is_empty,ne,call]
  | failed ne call =>
    refine ⟨?_,by simp⟩
    unfold write_all write_all_loop
    rw [loop]
    simp [write_all_loop.body,core.slice.Slice.is_empty,ne,call]
  | stalled ne call bad =>
    refine ⟨?_,by simp⟩
    unfold write_all write_all_loop
    rw [loop]
    rcases bad with z|big
    · simp [write_all_loop.body,core.slice.Slice.is_empty,ne,call,z]
    · simp [write_all_loop.body,core.slice.Slice.is_empty,ne,call,big]
  | @wrote s t u x y n ok out ne call pos bound suffix _ ih =>
    obtain ⟨z,hz,h⟩ := progress sink s t x n call pos bound ne
    have eq : z = y := by simp [Slice.eq_iff,hz,suffix]
    refine ⟨by rw [h,eq,ih.1],?_,?_⟩
    · obtain ⟨rest,r⟩ := ih.2.1
      exact ⟨rest,by rw [List.append_assoc,r,suffix,List.take_append_drop]⟩
    · intro yes
      rw [ih.2.2 yes,suffix,List.take_append_drop]

theorem transmit_result (sock : Socket S) {s t : S} {x : Bytes} {ok : Bool} {out : List U8}
    (trace : Transfer sock.SinkInst s x ok t out) :
    transmit sock s x = (if ok then sock.close_write t else .ok (false,t)) ∧
    out <+: x.val ∧ (ok → out = x.val) := by
  obtain ⟨write,h⟩ := transfer _ trace
  exact ⟨by cases ok <;> simp [transmit,write],h⟩

theorem packet (n : Usize) (member : Bool) :
    adapters.datagram n member = .ok true ↔ n = 16#usize ∧ member := by
  by_cases h : n = 16#usize <;> simp [adapters.datagram,h]

inductive Read (src : Source S) : S → Input → S → Prop where
  | retry {s t u v} (call : src.get s = .ok (.Interrupted,t)) (rest : Read src t v u) :
      Read src s v u
  | data {s t bytes} (call : src.get s = .ok (.Chunk bytes,t)) : Read src s (.Chunk bytes) t
  | eof {s t} (call : src.get s = .ok (.Eof,t)) : Read src s .Eof t
  | failed {s t} (call : src.get s = .ok (.Failed,t)) : Read src s .Failed t

theorem read_result {src : Source S} {s t : S} {v : Input} (trace : Read src s v t) :
    adapters.next src s = .ok (v,t) := by
  induction trace with
  | retry call _ ih =>
    rw [← ih]
    unfold adapters.next next_loop
    rw [loop]
    simp [next_loop.body,call]
  | data call | eof call | failed call =>
    unfold adapters.next next_loop
    rw [loop]
    simp [next_loop.body,call]

inductive Reads (src : Source S) : S → List Bytes → Bool → Prop where
  | data {s t bytes rest eof} (chunk : Read src s (.Chunk bytes) t)
      (tail : Reads src t rest eof) :
      Reads src s (alloc.vec.Vec.deref bytes :: rest) eof
  | eof {s t} (endRead : Read src s .Eof t) : Reads src s [] true
  | failed {s t} (error : Read src s .Failed t) : Reads src s [] false

/-- Unroll the extracted driver for a finite observation, counting chunks,
not interrupts. An incomplete observation cannot deliver a frame. -/
def drain (src : Source S) (limit : Usize) : Nat → S → Buffer → Result (Option Buffer)
  | 0, _, _ => .ok none
  | fuel+1, s, buf => do
    let (event,t) ← adapters.next src s
    match event with
    | .Chunk b =>
      let (fits,out) ← framing.feed buf (alloc.vec.Vec.deref b) limit
      if (turn true fits).2 == .back then drain src limit fuel t out else .ok none
    | .Eof => .ok (if Effect.release_frame ∈ (finished true).1 then some buf else none)
    | _ => .ok (if Effect.release_frame ∈ (finished false).1 then some buf else none)

theorem drain_eq {src : Source S} {s : S} {cs : List Bytes} {eof : Bool}
    (trace : Reads src s cs eof) (limit : Usize) (buf : Buffer) :
    drain src limit (cs.length+1) s buf = collect limit eof buf cs := by
  induction trace generalizing buf with
  | eof h | failed h => simp [drain,read_result h,collect]
  | data h _ ih =>
    rw [List.length_cons,drain]
    simp [read_result h,collect,ih]

theorem receive_result {src : Source S} {s : S} {cs : List Bytes} {eof : Bool}
    (trace : Reads src s cs eof) (limit : Usize) :
    drain src limit (cs.length+1) s (alloc.vec.Vec.new U8) ⦃ r =>
      r.map (fun v => v.val) =
        if eof ∧ (flatten cs).length ≤ limit.val then some (flatten cs) else none ⦄ := by
  rw [drain_eq trace]
  simpa using assembled limit eof cs (alloc.vec.Vec.new U8) (by simp)

open Transport Driver extracted_replica

def gates (create write sync rename parent : Bool) : Effect → Bool
  | .create_pending => create
  | .write_pending => write
  | .sync_pending => sync
  | .replace_vote => rename
  | .sync_parent => parent
  | _ => false

def published (c w f r d : Bool) :=
  Effect.mark_durable ∈ (path (gates c w f r d) flush).1

theorem publish_iff (c w f r d : Bool) :
    published c w f r d ↔ c ∧ w ∧ f ∧ r ∧ d := by
  unfold published
  cases c <;> cases w <;> cases f <;> cases r <;> cases d <;> decide

def completedOps (c w f r d : Bool) :=
  let g := gates c w f r d
  (path g flush).1.takeWhile g

theorem disk_path (c w f r d : Bool) :
    (path (gates c w f r d) flush).1 =
      [Effect.create_pending] ++ (if c then [Effect.write_pending] else []) ++
      (if c && w then [Effect.sync_pending] else []) ++
      (if c && w && f then [Effect.replace_vote] else []) ++
      (if c && w && f && r then [Effect.sync_parent] else []) ++
      (if c && w && f && r && d then [Effect.mark_durable] else []) ∧
    (completedOps c w f r d).foldl advance Stage.old =
      afterCut (if !c then 0 else if !w then 1 else if !f then 2 else if !r then 3
        else if !d then 4 else 5) := by
  cases c <;> cases w <;> cases f <;> cases r <;> cases d <;> exact ⟨rfl,rfl⟩

theorem failure_atomic {α : Type} (old new : α) (survives c w f r d : Bool) :
    reboot old new survives ((completedOps c w f r d).foldl advance Stage.old) =
      some (if c && w && f && r && (d || survives) then new else old) := by
  rw [(disk_path ..).2,crash_atomic]
  cases c <;> cases w <;> cases f <;> cases r <;> cases d <;> simp

/-- A single direction of a connection. The initial device states and the
read schedule may depend on the buffer being offered to the socket. -/
structure Link (W R : Type) where
  socket : Socket W
  source : Source R
  writer : Buffer → W
  reader : Buffer → R
  channel : Channel

variable {W R : Type}

def sendRead (l : Link W R) {α : Type} (parse : Bytes → Result (Option α))
    (buf : Buffer) : Result (Option α) := do
  let (sent,_) ← transmit l.socket (l.writer buf) (alloc.vec.Vec.deref buf)
  if !sent then .ok none else
    let frame ← drain l.source l.channel.limit ((l.channel.split buf.val).length+1)
      (l.reader buf) (alloc.vec.Vec.new U8)
    match frame with
    | none => .ok none
    | some v => parse (alloc.vec.Vec.deref v)

/-- Successful primitive schedules. No premise about the result of the
extracted write loop, drain loop, parser, or protocol. -/
def Delivered (l : Link W R) (buf : Buffer) :=
  ∃ t u bytes, Transfer l.socket.SinkInst (l.writer buf) (alloc.vec.Vec.deref buf) true t bytes ∧
    l.socket.close_write t = .ok (true,u) ∧
    Reads l.source (l.reader buf) (l.channel.split bytes) true

theorem link_eq (l : Link W R) {α : Type} (parse : Bytes → Result (Option α))
    (buf : Buffer) (h : Delivered l buf) :
    sendRead l parse buf = receive parse l.channel.limit true (l.channel.split buf.val) := by
  obtain ⟨t,u,bytes,trace,close,read⟩ := h
  obtain ⟨sent,_,all⟩ := transmit_result _ trace
  have eq : bytes = buf.val := by simpa [alloc.vec.Vec.deref] using all rfl
  rw [eq] at read
  simp [sendRead,sent,close,drain_eq read,receive]
  rfl

theorem send_failed (l : Link W R) {α : Type} (parse : Bytes → Result (Option α))
    (buf : Buffer) (t : W) (partialBytes : List U8) (ok : Bool)
    (trace : Transfer l.socket.SinkInst (l.writer buf) (alloc.vec.Vec.deref buf) ok t partialBytes)
    (failure : ok → ∃ u, l.socket.close_write t = .ok (false,u)) :
    sendRead l parse buf = .ok none := by
  have sent := (transmit_result _ trace).1
  cases ok
  · simp [sendRead,sent]
  · obtain ⟨u,close⟩ := failure rfl
    simp [sendRead,sent,close]

structure FileRun (F : Type) where
  device : Sink F
  initial : F
  create : Bool
  sync : Bool
  rename : Bool
  parent : Bool

variable {F : Type}

def persist (f : FileRun F) (bytes : Bytes) : Result Bool := do
  if !f.create then .ok false else
    let (ok,_) ← write_all f.device f.initial bytes
    .ok (decide (Effect.mark_durable ∈ (path (gates true ok f.sync f.rename f.parent) flush).1))

theorem persist_eq (f : FileRun F) (bytes : Bytes) {ok : Bool} {t : F} {out : List U8}
    (write : Transfer f.device f.initial bytes ok t out) :
    persist f bytes = .ok true ↔
      f.create ∧ ok ∧ f.sync ∧ f.rename ∧ f.parent ∧ out = bytes.val := by
  obtain ⟨w,_,all⟩ := transfer _ write
  by_cases c : f.create
  · simp [persist,c,w,← show ∀ a b c d e, published a b c d e ↔
      Effect.mark_durable ∈ (path (gates a b c d e) flush).1 from fun _ _ _ _ _ => Iff.rfl,publish_iff]
    grind
  · simp [persist,c]

open Aeneas.Concurrent.Durable
def call (c : Link W R) (id body : Bytes) (p : Bool) (b : U64) (m : U32) := do
  let h ← wire.request (op p) b
  let n ← wire.length m
  let sent ← framing.encode_request h.to_slice id n.to_slice body
  let got ← sendRead c (fun x => framing.request x id) sent
  .ok (sent,got)

def reply (c : Link W R) (sent body : Bytes) (ack : U8) (h l : U64) (n : U32) := do
  let header ← wire.response ack h l n
  let out ← framing.encode_reply sent header.to_slice body
  sendRead c (fun x => framing.reply x sent) out


theorem call_eq (tx : Link W R) (h : ∀ buf, Delivered tx buf) :
    call tx = request tx.channel := by
  funext id body p b m
  unfold call request
  simp only [link_eq tx _ _ (h _)]

theorem reply_eq (rx : Link W R) (h : ∀ buf, Delivered rx buf) :
    reply rx = response rx.channel := by
  funext sent body ack a l n
  unfold reply response
  simp only [link_eq rx _ _ (h _)]

/-- The fail-stop path cannot enter the response serializer. -/
def commitReply (f : FileRun F) (bytes : Bytes) (rx : Link W R) (sent log : Bytes) (b last : U64) (n : U32) := do
  let ok ← persist f bytes
  if ok then reply rx sent log 1#u8 b last n else .ok none

theorem no_reply (f : FileRun F) (bytes : Bytes) (rx : Link W R) (sent log : Bytes) (b last : U64) (n : U32)
    {ok : Bool} {t : F} {out : List U8} (trace : Transfer f.device f.initial bytes ok t out)
    (failed : ¬ (f.create ∧ ok ∧ f.sync ∧ f.rename ∧ f.parent)) :
    commitReply f bytes rx sent log b last n = .ok none := by
  have w := (transfer _ trace).1
  by_cases c : f.create
  · have no : ¬ published true ok f.sync f.rename f.parent := by
      rw [publish_iff]
      grind
    unfold published at no
    simp [commitReply,persist,c,w,no]
  · simp [commitReply,persist,c]

theorem create_failed (f : FileRun F) (bytes : Bytes) (rx : Link W R) (sent log : Bytes) (b last : U64) (n : U32)
    (failed : f.create = false) : commitReply f bytes rx sent log b last n = .ok none := by
  simp [commitReply,persist,failed]

def IOAccepted (file : FileRun F) (bytes : Bytes) (tx rx : Link W R) (id body : Bytes) (b : U64) (m : U32)
    (old : Image) (log : List Entry) (d : Disk) : Prop :=
  call tx id body false b m ⦃ r => ∃ x y z,
    r.2 = some (x,y,z) ∧ records log = .ok z.val ∧
    framing.payload z m = .ok true ∧
    transaction false b old z.val true = .ok (some (⟨b,b,z.val⟩,b,b,true)) ∧
    commitReply file bytes rx (alloc.vec.Vec.deref r.1) empty b b 0#u32 ⦃ reply => ∃ header h data,
      reply = some (h,data) ∧ h.val = header.val ∧ wire.unresponse header = .ok (1#u8,b,b,0#u32) ∧
      framing.payload data 0#u32 = .ok true ∧ data.val = [] ∧
      wire.valid_reply (op false) b 1#u8 b b true = .ok true ∧
      ∃ xs, logRound log = .ok xs ∧ recover xs = d ⦄ ⦄


def snapshot (diskId : Bytes) (b last : U64) (log : List U8) : Result (List U8) := do
  let hdr ← wire.snapshot 1364209713#u32 b last
  let data := hdr.val ++ diskId.val ++ log
  .ok (data ++ data.map (fun x => ~~~x))

theorem io_prepare (tx rx : Link W R) (id log : Bytes) (b : U64) (n : U32)
    (old : Image) (payload : log.val = old.log) (width : log.val.length = n.val)
    (file : FileRun F) (bytes diskId : Bytes) (send : ∀ buf, Delivered tx buf)
    (answer : ∀ buf, Delivered rx buf)
    (encoded : snapshot diskId b old.last log.val = .ok bytes.val)
    {t : F} {out : List U8} (trace : Transfer file.device file.initial bytes true t out)
    (barriers : file.create ∧ file.sync ∧ file.rename ∧ file.parent)
    (fits : 9 + id.val.length + 4 ≤ tx.channel.limit.val)
    (room : 9 + id.val.length + 4 + 21 + log.val.length ≤ rx.channel.limit.val)
    (positive : b ≠ 0#u64) (bounded : old.last ≤ old.high)
    (fresh : old.high < b) (zero : old.last = 0#u64 → n = 0#u32) :
    snapshot diskId b old.last old.log = .ok out ∧
    call tx id empty true b 0#u32 ⦃ r => ∃ x y z,
      r.2 = some (x,y,z) ∧ z.val = [] ∧
      transaction true b old z.val true =
        .ok (some (⟨b,old.last,old.log⟩,b,old.last,true)) ∧
      commitReply file bytes rx (alloc.vec.Vec.deref r.1) log b old.last n ⦃ reply =>
        ∃ header h data, reply = some (h,data) ∧ h.val = header.val ∧
          wire.unresponse header = .ok (1#u8,b,old.last,n) ∧
          wire.valid_reply (op true) b 1#u8 b old.last (decide (n = 0#u32)) = .ok true ∧
          framing.payload data n = .ok true ∧ data.val = old.log ⦄ ⦄ := by
  obtain ⟨_,_,eq⟩ := transfer _ trace
  have saved := (persist_eq file bytes trace).mpr
    ⟨barriers.1,rfl,barriers.2.1,barriers.2.2.1,barriers.2.2.2,eq rfl⟩
  refine ⟨by rw [← payload,encoded,eq rfl],?_⟩
  simpa [call_eq tx send,commitReply,saved,reply_eq rx answer] using
    framed_prepare tx.channel rx.channel id log b n old payload width fits room positive bounded fresh zero

theorem io_verified (tx rx : Link W R) (file : FileRun F) (diskId bytes id body : Bytes)
    (b : U64) (m : U32) (old : Image) (s : State Entry) (d : Disk)
    (send : ∀ buf, Delivered tx buf) (answer : ∀ buf, Delivered rx buf)
    (encoded : snapshot diskId b b body.val = .ok bytes.val)
    {ok : Bool} {t : F} {out : List U8}
    (write : Transfer file.device file.initial bytes ok t out)
    (proposal : records (s.logs b) = .ok body.val) (width : body.val.length = m.val)
    (legal : m.val ≤ 1900544 ∧ m.val % 29 = 0)
    (fits : 9 + id.val.length + 4 + body.val.length ≤ tx.channel.limit.val)
    (room : 9 + id.val.length + 4 + body.val.length + 21 ≤ rx.channel.limit.val)
    (positive : b ≠ 0#u64) (allowed : model.allow false b old.high old.last) :
    (persist file bytes = .ok true ∧ Reach (tcpRules old.log body.val m) s ∧
      chosen (tcpRules old.log body.val m) s b ∧ IOAccepted file bytes tx rx id body b m old (s.logs b) d) ↔
    ((file.create ∧ ok ∧ file.sync ∧ file.rename ∧ file.parent ∧
        snapshot diskId b b body.val = .ok out) ∧
      Reach Replica.model s ∧ chosen Replica.model s b ∧
      (s.logs b).foldl applySpec ({} : World).disk = d ∧ Corresponds d) := by
  have refinement (saved : persist file bytes = .ok true) : IOAccepted file bytes tx rx id body b m old (s.logs b) d ↔
      Accepted tx.channel rx.channel id body b m old (s.logs b) d := by
    unfold IOAccepted Accepted
    simp only [call_eq tx send,commitReply,saved,reply_eq rx answer]
    simp
  rw [and_congr_right (fun saved => and_congr_right (fun _ => and_congr_right (fun _ => refinement saved))),
    framed_verified _ _ _ _ _ _ _ _ _ proposal width legal fits room positive allowed,
    persist_eq file bytes write,encoded]
  simp only [Result.ok.injEq, show bytes.val = out ↔ out = bytes.val from eq_comm]

/-- Recovery checks the exact length obtained from file metadata. -/
def reload (src : Source S) (s : S) (len : Usize) (fuel : Nat) : Result (Option Buffer) := do
  let got ← drain src len fuel s (alloc.vec.Vec.new U8)
  match got with
  | none => .ok none
  | some bytes => .ok (if bytes.val.length = len.val then some bytes else none)

theorem reload_exact {src : Source S} {s : S} {cs : List Bytes} {eof : Bool}
    (trace : Reads src s cs eof) (len : Usize) :
    reload src s len (cs.length+1) ⦃ r => r.map (fun v => v.val) =
      if eof ∧ (flatten cs).length = len.val then some (flatten cs) else none ⦄ := by
  unfold reload
  apply spec_bind (receive_result trace len)
  intro r h
  cases r with
  | none => simp at h ⊢; grind
  | some v =>
    simp at h
    simp [h.1,h.2.2]

theorem restart {src : Source S} {s : S} {cs : List Bytes} (trace : Reads src s cs true)
    (file : FileRun F) (bytes : Bytes) {ok : Bool} {t : F} {out : List U8}
    (write : Transfer file.device file.initial bytes ok t out)
    (ack : persist file bytes = .ok true) (stable : flatten cs = out)
    (len : Usize) (lengthEq : out.length = len.val) :
    reload src s len (cs.length+1) ⦃ r => r.map (fun v => v.val) = some bytes.val ⦄ := by
  obtain ⟨_,_,_,_,_,eq⟩ := (persist_eq file bytes write).mp ack
  apply spec_mono (reload_exact trace len)
  intro r h
  rw [← eq]
  simpa [stable,lengthEq] using h

end Aeneas.Concurrent.Replica.Adapter
