module
public import Aeneas.Concurrent.StreamProof
@[expose] public section
open Aeneas.Std Aeneas.Std.WP Aeneas.Concurrent.Durable
namespace Aeneas.Concurrent.Replica.Stream
open Transport Wire

def receive {α : Type} (parse : Bytes → Result (Option α)) (limit : Usize)
    (eof : Bool) (chunks : List Bytes) : Result (Option α) := do
  let frame ← collect limit eof (alloc.vec.Vec.new U8) chunks
  match frame with
  | none => .ok none
  | some v => parse (alloc.vec.Vec.deref v)

theorem received {α : Type} (parse : Bytes → Result (Option α)) (limit : Usize)
    (chunks : List Bytes) (fits : (flatten chunks).length ≤ limit.val)
    (P : Option α → Prop) (step : ∀ x : Bytes, x.val = flatten chunks → parse x ⦃ P ⦄) :
    receive parse limit true chunks ⦃ P ⦄ := by
  unfold receive
  apply spec_bind (assembled limit true chunks _ (by simp))
  intro r hr
  cases r with
  | none => simp [fits] at hr
  | some v =>
    simp [fits] at hr
    apply step
    simpa [alloc.vec.Vec.deref] using hr

theorem blocked {α : Type} (parse : Bytes → Result (Option α)) (limit : Usize)
    (chunks : List Bytes) (eof : Bool) (bad : ¬ (eof ∧ (flatten chunks).length ≤ limit.val)) :
    receive parse limit eof chunks ⦃ r => r = none ⦄ := by
  unfold receive
  apply spec_bind (assembled limit eof chunks _ (by simp))
  intro r hr
  cases r
  · simp
  · simp [bad] at hr

theorem no_splice (x sent wrong : Bytes) (rest : List U8)
    (bytes : x.val = wrong.val ++ rest) (len : wrong.val.length = sent.val.length)
    (ne : wrong.val ≠ sent.val) : framing.reply x sent ⦃ r => r = none ⦄ := by
  apply spec_mono (reply_sound x sent)
  intro r sound
  cases r with
  | none => rfl
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have eq := (sound a b rfl).2
    exfalso
    apply ne
    calc
      wrong.val = (wrong.val ++ rest).take sent.val.length := by rw [← len,List.take_left]
      _ = sent.val := by rw [← bytes,eq,List.append_assoc,List.take_left]


/-- Each transport supplies an arbitrary ordered partition of the bytes written. -/
structure Channel where
  limit : Usize
  split : List U8 → List Bytes
  ordered : ∀ xs, flatten (split xs) = xs

def record (e : Entry) : Result (List U8) :=
  let (tag,v,t,n,d) := match e.2 with
    | .submit v => (0#u8,v,0#u32,0#u64,0#u64)
    | .lease t n d => (1#u8,0#u32,t,n,d)
    | .reply v t n => (2#u8,v,t,n,0#u64)
  do
  let job ← wire.job e.1 tag v t
  let times ← wire.times n d
  .ok (job.val ++ times.val)

def records : List Entry → Result (List U8)
  | [] => .ok []
  | e :: es => do
    let bytes ← record e
    let rest ← records es
    .ok (bytes ++ rest)

theorem record_width (e : Entry) : ∃ xs, record e = .ok xs ∧ xs.length = 29 := by
  obtain ⟨i,c⟩ := e
  cases c <;> simp [record,wire.job,wire.times,lift,Array.index_usize]

theorem records_width (es : List Entry) : ∃ xs, records es = .ok xs ∧ xs.length = es.length * 29 := by
  induction es with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨x,hx,w⟩ := record_width e
    obtain ⟨xs,hs,ws⟩ := ih
    exact ⟨x ++ xs,by simp [records,hx,hs],by simp [w,ws]; grind⟩


/-- The caller retains exactly the buffer written on this connection. -/
def request (c : Channel) (id body : Bytes) (p : Bool) (b : U64) (m : U32) := do
  let h ← wire.request (op p) b
  let n ← wire.length m
  let sent ← framing.encode_request h.to_slice id n.to_slice body
  let got ← receive (fun x => framing.request x id) c.limit true (c.split sent.val)
  .ok (sent,got)

def response (c : Channel) (sent body : Bytes) (ack : U8) (h l : U64) (n : U32) := do
  let header ← wire.response ack h l n
  let out ← framing.encode_reply sent header.to_slice body
  receive (fun x => framing.reply x sent) c.limit true (c.split out.val)

theorem request_ok (c : Channel) (id body : Bytes) (p : Bool) (b : U64) (m : U32)
    (fits : 9 + id.val.length + 4 + body.val.length ≤ c.limit.val)
    (width : body.val.length = m.val) :
    request c id body p b m ⦃ r => ∃ h n x y z,
      r.2 = some (x,y,z) ∧ r.1.val = x.val ++ id.val ++ y.val ++ z.val ∧
      x.val = h.val ∧ y.val = n.val ∧ wire.unrequest h = .ok (op p,b) ∧
      wire.unlength n = .ok m ∧ framing.payload z m = .ok true ∧ z.val = body.val ∧ x.val.length = 9 ∧ y.val.length = 4 ⦄ := by
  obtain ⟨h,he⟩ : ∃ h, wire.request (op p) b = .ok h := by
    simp [wire.request,lift,Array.index_usize]
  obtain ⟨n,ne⟩ : ∃ n, wire.length m = .ok n := by
    simp [wire.length,lift,Array.index_usize]
  have a := request_roundtrip (op p) b
  have d := length_roundtrip m
  rw [he] at a
  rw [ne] at d
  unfold request
  rw [he,ne]
  simp
  apply spec_bind (encode_request _ _ _ _ (by simpa using fits.trans (show c.limit.val ≤ Usize.max by have := c.limit.hBounds; simp [Usize.max,Usize.numBits] at *; grind)))
  intro sent hs
  apply spec_bind (received _ _ _ (by simp [c.ordered,hs]; grind) _
    (fun x ex => request_complete x id h.val n.val body.val
      (by simp [ex,c.ordered,hs]) (by simp) (by simp)))
  intro r hr
  cases r with
  | none => contradiction
  | some v =>
    obtain ⟨x,y,z⟩ := v
    simp at hr
    simp only [spec_ok]
    exact ⟨h,n,x,y,z,rfl,by simp [hs,hr],hr.1,hr.2.1,by simpa using a,by simpa using d,
      (size z m).mpr (by rw [hr.2.2,width]),hr.2.2,by simp [hr],by simp [hr]⟩

theorem response_ok (c : Channel) (sent body : Bytes) (ack : U8) (h l : U64) (n : U32)
    (fits : sent.val.length + 21 + body.val.length ≤ c.limit.val)
    (width : body.val.length = n.val) :
    response c sent body ack h l n ⦃ r => ∃ header x z,
      r = some (x,z) ∧ x.val = header.val ∧ wire.unresponse header = .ok (ack,h,l,n) ∧
      framing.payload z n = .ok true ∧ z.val = body.val ⦄ := by
  obtain ⟨header,he⟩ : ∃ header, wire.response ack h l n = .ok header := by
    simp [wire.response,lift,Array.index_usize]
  have a := response_roundtrip ack h l n
  rw [he] at a
  unfold response
  rw [he]
  simp
  apply spec_bind (encode_reply _ _ _ (by simpa using fits.trans (show c.limit.val ≤ Usize.max by have := c.limit.hBounds; simp [Usize.max,Usize.numBits] at *; grind)))
  intro out ho
  apply spec_mono (received _ _ _ (by simp [c.ordered,ho]; grind) _
    (fun x ex => reply_complete x sent header.val body.val (by simp [ex,c.ordered,ho]) (by simp)))
  intro r hr
  cases r with
  | none => contradiction
  | some v =>
    obtain ⟨x,z⟩ := v
    simp at hr
    exact ⟨header,x,z,rfl,hr.1,by simpa using a,(size z n).mpr (by rw [hr.2,width]),hr.2⟩

def empty : Bytes := alloc.vec.Vec.deref (alloc.vec.Vec.new U8)

/-- A successful prepare retains the prior image's log and returns exactly
those bytes under the new promise and the previous accepted ballot. -/
theorem framed_prepare (tx rx : Channel) (id log : Bytes) (b : U64) (n : U32)
    (old : Image) (payload : log.val = old.log) (width : log.val.length = n.val)
    (fits : 9 + id.val.length + 4 ≤ tx.limit.val)
    (room : 9 + id.val.length + 4 + 21 + log.val.length ≤ rx.limit.val)
    (positive : b ≠ 0#u64) (bounded : old.last ≤ old.high)
    (fresh : old.high < b) (zero : old.last = 0#u64 → n = 0#u32) :
    request tx id empty true b 0#u32 ⦃ r => ∃ x y z,
      r.2 = some (x,y,z) ∧ z.val = [] ∧
      transaction true b old z.val true =
        .ok (some (⟨b,old.last,old.log⟩,b,old.last,true)) ∧
      response rx (alloc.vec.Vec.deref r.1) log 1#u8 b old.last n ⦃ reply =>
        ∃ header h data, reply = some (h,data) ∧ h.val = header.val ∧
          wire.unresponse header = .ok (1#u8,b,old.last,n) ∧
          wire.valid_reply (op true) b 1#u8 b old.last (decide (n = 0#u32)) = .ok true ∧
          framing.payload data n = .ok true ∧ data.val = old.log ⦄ ⦄ := by
  apply spec_mono (request_ok tx id empty true b 0#u32 (by simpa [empty,alloc.vec.Vec.deref] using fits) rfl)
  intro r hr
  obtain ⟨_,_,x,y,z,got,sent,_,_,_,_,_,eq,xw,yw⟩ := hr
  refine ⟨x,y,z,got,eq,?_,?_⟩
  · exact installed_log true b old z.val positive (fun _ => eq) fresh
  · have bound : (alloc.vec.Vec.deref r.1).val.length + 21 + log.val.length ≤ rx.limit.val := by
      simp [alloc.vec.Vec.deref,sent,xw,yw,eq,empty]
      grind
    apply spec_mono (response_ok rx _ log 1#u8 b old.last n bound width)
    intro reply hr
    obtain ⟨header,h,data,got,bytes,decoded,sz,e⟩ := hr
    refine ⟨header,h,data,got,bytes,decoded,?_,sz,e.trans payload⟩
    simp [response_valid,op]
    grind

/-- An accept must install the parsed proposal and return a validated, empty
acknowledgment on the connection carrying that exact proposal. -/
def Accepted (tx rx : Channel) (id body : Bytes) (b : U64) (m : U32)
    (old : Image) (log : List Entry) (d : Disk) : Prop :=
  request tx id body false b m ⦃ r => ∃ x y z,
    r.2 = some (x,y,z) ∧ records log = .ok z.val ∧
    framing.payload z m = .ok true ∧
    transaction false b old z.val true = .ok (some (⟨b,b,z.val⟩,b,b,true)) ∧
    response rx (alloc.vec.Vec.deref r.1) empty 1#u8 b b 0#u32 ⦃ reply => ∃ header h data,
      reply = some (h,data) ∧ h.val = header.val ∧ wire.unresponse header = .ok (1#u8,b,b,0#u32) ∧
      framing.payload data 0#u32 = .ok true ∧ data.val = [] ∧
      wire.valid_reply (op false) b 1#u8 b b true = .ok true ∧
      ∃ xs, logRound log = .ok xs ∧ recover xs = d ⦄ ⦄

theorem framed_verified (tx rx : Channel) (id body : Bytes) (b : U64) (m : U32)
    (old : Image) (s : State Entry) (d : Disk)
    (proposal : records (s.logs b) = .ok body.val) (width : body.val.length = m.val)
    (legal : m.val ≤ 1900544 ∧ m.val % 29 = 0)
    (fits : 9 + id.val.length + 4 + body.val.length ≤ tx.limit.val)
    (room : 9 + id.val.length + 4 + body.val.length + 21 ≤ rx.limit.val)
    (positive : b ≠ 0#u64) (allowed : model.allow false b old.high old.last) :
    (Reach (tcpRules old.log body.val m) s ∧ chosen (tcpRules old.log body.val m) s b ∧
      Accepted tx rx id body b m old (s.logs b) d) ↔
    (Reach Replica.model s ∧ chosen Replica.model s b ∧
      (s.logs b).foldl applySpec ({} : World).disk = d ∧ Corresponds d) := by
  rw [← tcp_verified old.log body.val m legal]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro done
    obtain ⟨_,_,_,_,_,_,_,_,resp⟩ := spec_exists done
    obtain ⟨_,_,_,_,_,_,_,_,_,_,replay⟩ := spec_exists resp
    exact replay
  · intro replay
    apply spec_mono (request_ok tx id body false b m fits width)
    intro r hr
    obtain ⟨_,_,x,y,z,got,sent,_,_,_,_,sz,eq,xw,yw⟩ := hr
    refine ⟨x,y,z,got,by rw [eq,proposal],sz,?_,?_⟩
    · exact installed_log false b old z.val positive (by simp) allowed
    · have bound : (alloc.vec.Vec.deref r.1).val.length + 21 + empty.val.length ≤ rx.limit.val := by
        simp [alloc.vec.Vec.deref,sent,xw,yw,eq,empty]
        grind
      apply spec_mono (response_ok rx _ empty 1#u8 b b 0#u32 bound rfl)
      intro reply hr
      obtain ⟨header,h,data,got,bytes,decoded,sz,e⟩ := hr
      exact ⟨header,h,data,got,bytes,decoded,sz,e,by simp [op,response_valid],replay⟩

end Aeneas.Concurrent.Replica.Stream
