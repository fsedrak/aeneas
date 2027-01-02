module
public import Aeneas.Concurrent.Transport
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Durable
namespace Aeneas.Concurrent.Replica.Transport
open Wire extracted_replica

def op (p : Bool) : U8 := if p then 1#u8 else 2#u8

def fields (p : Bool) (b : U64) := do
  let buf ← wire.request (op p) b
  wire.unrequest buf

def terms (h l : U64) := do
  let buf ← wire.snapshot 1364209713#u32 h l
  wire.unsnapshot buf

def header (a : Answer) (n : U32) := do
  let buf ← wire.response (if a.2.2 then 1#u8 else 0#u8) a.1 a.2.1 n
  wire.unresponse buf

/-- One fully delivered prepare or accept RPC. The stream adapter supplies
an exact, size-checked payload. A rejected header cannot release a response. -/
def transaction (p : Bool) (b : U64) (old : Image) (payload : List U8)
    (member : Bool) : Result (Option (Image × Answer)) := do
  let (tag,t) ← fields p b
  let valid ← wire.route tag t member payload.isEmpty
  if Effect.process_vote ∈ (inbound valid).1 then
    let (_,phase,_) ← wire.action tag t old.high old.last
    let res ← Replica.run phase t old.high old.last program
    match res with
    | none => .ok none
    | some a =>
      let saved ← save old payload a.1 a.2.1
      match saved with
      | none => .ok none
      | some img =>
        let (_,h,l) ← terms img.high img.last
        .ok (some (⟨h,l,img.log⟩,a))
  else .ok none

def applied (p : Bool) (b : U64) (old : Image) (payload : List U8) :=
  let a := answer p b old.high old.last
  (Image.mk a.1 a.2.1 (if old.last = a.2.1 then old.log else payload),a)

theorem process (p : Bool) (b : U64) (old : Image) (payload : List U8)
    (positive : b ≠ 0#u64) (shape : p → payload = []) :
    transaction p b old payload true = .ok (some (applied p b old payload)) := by
  have r : wire.route (op p) b true payload.isEmpty = .ok true := by
    rw [admission]
    cases p <;> simp [op,positive,shape]
  have act : wire.action (op p) b old.high old.last = .ok (true,p,false) := by
    cases p <;> simp [wire.action,op]
  have f : fields p b = .ok (op p,b) := request_roundtrip _ _
  have snapshot (h l) : terms h l = .ok (1364209713#u32,h,l) := snapshot_roundtrip _ _ _
  simp [transaction,f,r,server,act,program,ordered,durable,snapshot,applied]

theorem installed_log (p : Bool) (b : U64) (old : Image) (payload : List U8)
    (positive : b ≠ 0#u64) (shape : p → payload = [])
    (allowed : model.allow p b old.high old.last) :
    transaction p b old payload true = .ok (some
      (⟨b,if p then old.last else b,if p then old.log else payload⟩,
       b,if p then old.last else b,true)) := by
  rw [process p b old payload positive shape]
  cases p
  · change b = old.high ∧ old.last < b at allowed
    obtain ⟨rfl,lt⟩ := allowed
    simp [applied,answer,lt,lt.ne]
  · change old.high < b at allowed
    simp [applied,answer,allowed]

theorem foreign_peer (p : Bool) (b : U64) (old : Image) (payload : List U8) :
    transaction p b old payload false = .ok none := by
  have f : fields p b = .ok (op p,b) := request_roundtrip _ _
  simp [transaction,f,wire.route,server]

theorem ack (p : Bool) (b : U64) (old : Image) (payload : List U8)
    (positive : b ≠ 0#u64) (shape : p → payload = []) :
    (∃ img h l, transaction p b old payload true = .ok (some (img,h,l,true))) ↔
      model.allow p b old.high old.last := by
  rw [process p b old payload positive shape]
  cases p <;> simp [applied,answer,model] <;> split <;> simp [*]
  grind

theorem deliver (p : Bool) (b : U64) (old : Image) (n : U32)
    (bounded : old.last ≤ old.high) (empty : old.last = 0#u64 → n = 0#u32)
    (body : p = false → n = 0#u32) (yes : model.allow p b old.high old.last) :
    let a := answer p b old.high old.last
    header a n = .ok (1#u8,a.1,a.2.1,n) ∧
    wire.valid_reply (op p) b 1#u8 a.1 a.2.1 (decide (n = 0#u32)) = .ok true ∧
    Effect.read_payload ∈ (outbound true true true).1 := by
  have raw (a : Answer) : header a n =
      .ok ((if a.2.2 then 1#u8 else 0#u8),a.1,a.2.1,n) := response_roundtrip _ _ _ _
  cases p <;> simp [model] at yes <;>
    simp [raw,answer,yes,response_valid,op,client_gate] <;> grind


def jobRound (i : U32) (op : U8) (v t : U32) := do
  let buf ← wire.job i op v t
  wire.unjob buf

def timeRound (n d : U64) := do
  let buf ← wire.times n d
  wire.untimes buf

def entry (e : Entry) : Result Entry :=
  let (i,cmd) := e
  let (tag,v,t,n,d) := match cmd with
    | .submit v => (0#u8,v,0#u32,0#u64,0#u64)
    | .lease t n d => (1#u8,0#u32,t,n,d)
    | .reply v t n => (2#u8,v,t,n,0#u64)
  do
  let (j,k,w,u) ← jobRound i tag v t
  let (now,expiry) ← timeRound n d
  .ok (j,if k = 0#u8 then .submit w else if k = 1#u8 then .lease u now expiry else .reply w u now)

theorem entry_eq (e : Entry) : entry e = .ok e := by
  have job (i k v t) : jobRound i k v t = .ok (i,k,v,t) := job_roundtrip _ _ _ _
  have clock (n d) : timeRound n d = .ok (n,d) := times_roundtrip _ _
  obtain ⟨i,c⟩ := e
  cases c <;> simp [entry,job,clock]

def logRound : List Entry → Result (List Entry)
  | [] => .ok []
  | e :: xs => do
    let head ← entry e
    let tail ← logRound xs
    .ok (head :: tail)

theorem log_eq (xs : List Entry) : logRound xs = .ok xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [logRound,entry_eq,ih]

/-- A complete exchange with exact-length stream reads. The client exposes
only a validated positive reply. n is the response payload size. -/
def round (p : Bool) (b : U64) (old : Image) (payload : List U8)
    (n : U32) : Result (Option Image) := do
  let r ← transaction p b old payload true
  match r with
  | none => .ok none
  | some (img,a) =>
    if a.2.2 then
      let (flag,h,l,len) ← header a n
      let ok ← wire.valid_reply (op p) b flag h l (decide (len = 0#u32))
      if Effect.read_payload ∈ (outbound true true ok).1 then
        let legal ← wire.size_ok len
        if legal then .ok (some img) else .ok none
      else .ok none
    else .ok none

theorem completed (p : Bool) (b : U64) (old : Image) (payload : List U8) (n : U32)
    (positive : b ≠ 0#u64) (shape : p → payload = [])
    (bounded : old.last ≤ old.high) (empty : old.last = 0#u64 → n = 0#u32)
    (body : p = false → n = 0#u32) (size : n.val ≤ 1900544 ∧ n.val % 29 = 0) :
    (∃ img, round p b old payload n = .ok (some img)) ↔
      model.allow p b old.high old.last := by
  have eq := process p b old payload positive shape
  by_cases yes : model.allow p b old.high old.last
  · obtain ⟨hdr,valid,gate⟩ := deliver p b old n bounded empty body yes
    have bit : (answer p b old.high old.last).2.2 = true := by
      cases p <;> simp [model] at yes <;> simp [answer,yes]
      grind
    exact iff_of_true ⟨(applied p b old payload).1,by
      simp [round,eq,applied,bit,hdr,valid,gate,(aligned n).mpr size]⟩ yes
  · have bit := (rejected p b old payload yes).1
    simp [round,eq,applied,bit,yes]

theorem snapshot_valid (p : Bool) (b : U64) (old : Image) (payload : List U8)
    (bounded : old.last ≤ old.high)
    (empty : old.last = 0#u64 → old.log = []) :
    let img := (applied p b old payload).1
    wire.recovery 1364209713#u32 img.high img.last img.log.isEmpty true true = .ok true := by
  dsimp only
  rw [restore]
  cases p <;> simp [applied,answer] <;> split <;> simp <;> grind

theorem ping (b h l : U64) :
    wire.action 3#u8 b h l = .ok (false,false,true) ↔ b ≠ 0#u64 ∧ b = h ∧ b = l := by
  simp [wire.action,and_assoc]

def udpFields (m : U32) (p : Packet) := do
  let buf ← wire.packet m p.id p.value p.token
  wire.unpacket buf

def datagram (reply : Bool) (p : Packet) : Result (Option Packet) := do
  let magic := if reply then 1095905329#u32 else 1095839793#u32
  let (m,i,v,t) ← udpFields magic p
  let ok ← wire.valid_worker reply m t
  if ok then .ok (some ⟨i,v,t⟩) else .ok none

theorem packet_ok (reply : Bool) (p : Packet) (fresh : p.token ≠ 0#u32) :
    datagram reply p = .ok (some p) := by
  have law (m : U32) : udpFields m p = .ok (m,p.id,p.value,p.token) := packet_roundtrip _ _ _ _
  have valid := (worker_valid reply (if reply then 1095905329#u32 else 1095839793#u32)
    p.token).mpr ⟨fresh,rfl⟩
  unfold datagram
  simp [valid,law]

theorem worker_exchange (p : Packet) (fresh : p.token ≠ 0#u32) :
    datagram false p = .ok (some p) ∧ datagram true (worker p) = .ok (some p) := by
  rw [worker_eq]
  exact ⟨packet_ok _ _ fresh,packet_ok _ _ fresh⟩


/-- The response size is supplied by the exact-read adapter. Empty
history and accept acknowledgments carry no log. -/
noncomputable def tcpRules (before incoming : List U8) (n : U32) : Rules :=
  { impl with
    allow := fun p b h l =>
      ∃ img, round p b ⟨h,l,before⟩ (if p then [] else incoming)
        (if p ∧ l ≠ 0#u64 then n else 0#u32) = .ok (some img) }

variable {before incoming : List U8} {n : U32} {s t : State Entry}

theorem allow_tcp (size : n.val ≤ 1900544 ∧ n.val % 29 = 0)
    (p : Bool) (b h l : U64) (bound : l ≤ h) :
    (tcpRules before incoming n).allow p b h l ↔ model.allow p b h l := by
  by_cases zero : b = 0#u64
  · subst b
    have f : fields p 0#u64 = .ok (op p,0#u64) := request_roundtrip _ _
    cases p <;> simp [tcpRules,round,transaction,f,wire.route,server,model]
  · apply completed p b ⟨h,l,before⟩ _ _ zero _ bound
    · intro z; change l = 0#u64 at z; simp [z]
    · intro z; simp [z]
    · split
      · exact size
      · decide
    · simp_all

theorem step_tcp (size : n.val ≤ 1900544 ∧ n.val % 29 = 0) (h : Bounds s) :
    Step (tcpRules before incoming n) s t ↔ Step impl s t := by
  have agree (p : Bool) (b : U64) (i : Node) :
      (tcpRules before incoming n).allow p b (s.high i) (s.last i) ↔
        impl.allow p b (s.high i) (s.last i) := by
    rw [correspondence]
    exact allow_tcp size _ _ _ _ (h.bound i)
  constructor
  · intro st
    cases st with
    | idle => exact .idle
    | prepare e => exact .prepare ((agree _ _ _).mp e)
    | issue e q => exact .issue ((agree _ _ _).mp e) q
    | accept e v => exact .accept ((agree _ _ _).mp e) v
  · intro st
    cases st with
    | idle => exact .idle
    | prepare e => exact .prepare ((agree _ _ _).mpr e)
    | issue e q => exact .issue ((agree _ _ _).mpr e) q
    | accept e v => exact .accept ((agree _ _ _).mpr e) v

theorem reach_tcp (size : n.val ≤ 1900544 ∧ n.val % 29 = 0) :
    Reach (tcpRules before incoming n) s ↔ Reach impl s := by
  constructor
  · intro r
    induction r with
    | init => exact .init
    | next _ ev ih =>
      have h := ih
      rw [correspondence] at h
      exact .next ih ((step_tcp size (bounds h)).mp ev)
  · intro r
    induction r with
    | init => exact .init
    | next prev ev ih =>
      rw [correspondence] at prev
      exact .next ih ((step_tcp size (bounds prev)).mpr ev)

theorem tcp_verified (before incoming : List U8) (n : U32)
    (size : n.val ≤ 1900544 ∧ n.val % 29 = 0) (s : State Entry) (b : U64) (d : Disk) :
    (Reach (tcpRules before incoming n) s ∧ chosen (tcpRules before incoming n) s b ∧
      (∃ xs, logRound (s.logs b) = .ok xs ∧ recover xs = d)) ↔
    (Reach Replica.model s ∧ chosen Replica.model s b ∧
      (s.logs b).foldl applySpec ({} : World).disk = d ∧ Corresponds d) := by
  rw [reach_tcp size,← verified]
  simp [log_eq,chosen,tcpRules]

end Aeneas.Concurrent.Replica.Transport
