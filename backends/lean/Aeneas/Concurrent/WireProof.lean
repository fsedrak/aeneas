module
public import Aeneas.Concurrent.Wire
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica.Wire
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def value (xs : List Byte) := (BitVec.fromLEBytes xs).toNat

theorem be64 (x : U64) :
    core.num.U64.from_be_bytes (core.num.U64.to_be_bytes x) = x := by
  obtain ⟨v⟩ := x
  simp only [UScalar.mk.injEq,core.num.U64.from_be_bytes,core.num.U64.to_be_bytes,BitVec.fromBEBytes,
    BitVec.toBEBytes]
  apply BitVec.eq_of_toNat_eq
  change value ((core.num.U64.to_be_bytes ⟨v⟩).val.map U8.bv).reverse = v.toNat
  simp [Function.comp_def,core.num.U64.to_be_bytes,BitVec.toBEBytes]
  unfold value
  rw [BitVec.fromLEBytes_toLEBytes (by decide : UScalarTy.U64.numBits % 8 = 0)]
  rfl

theorem be32 (x : U32) :
    core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x := by
  obtain ⟨v⟩ := x
  simp only [UScalar.mk.injEq,core.num.U32.from_be_bytes,core.num.U32.to_be_bytes,BitVec.fromBEBytes,
    BitVec.toBEBytes]
  apply BitVec.eq_of_toNat_eq
  change value ((core.num.U32.to_be_bytes ⟨v⟩).val.map U8.bv).reverse = v.toNat
  simp [Function.comp_def,core.num.U32.to_be_bytes,BitVec.toBEBytes]
  unfold value
  rw [BitVec.fromLEBytes_toLEBytes (by decide : UScalarTy.U32.numBits % 8 = 0)]
  rfl

theorem parts4 (a : Aeneas.Std.Array U8 4#usize) :
    Aeneas.Std.Array.make 4#usize [a.val[0]'(by simp), a.val[1]'(by simp), a.val[2]'(by simp), a.val[3]'(by simp)] = a := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by grind
    rcases e with rfl | rfl | rfl | rfl <;> rfl

theorem parts8 (a : Aeneas.Std.Array U8 8#usize) :
    Aeneas.Std.Array.make 8#usize [a.val[0]'(by simp), a.val[1]'(by simp), a.val[2]'(by simp), a.val[3]'(by simp), a.val[4]'(by simp), a.val[5]'(by simp), a.val[6]'(by simp), a.val[7]'(by simp)] = a := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by grind
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem request_roundtrip (x0 : U8) (x1 : U64) :
    (do let buf ← wire.request x0 x1; wire.unrequest buf) = .ok (x0,x1) := by
  simp [wire.request,wire.unrequest,Array.index_usize,lift]
  simp [parts8,be64]

theorem client_roundtrip (x0 : U8) (x1 : U32) (x2 : U32) :
    (do let buf ← wire.client x0 x1 x2; wire.unclient buf) = .ok (x0,x1,x2) := by
  simp [wire.client,wire.unclient,Array.index_usize,lift]
  simp [parts4,be32]

theorem response_roundtrip (x0 : U8) (x1 : U64) (x2 : U64) (x3 : U32) :
    (do let buf ← wire.response x0 x1 x2 x3; wire.unresponse buf) = .ok (x0,x1,x2,x3) := by
  simp [wire.response,wire.unresponse,Array.index_usize,lift]
  simp [parts8,be64,parts4,be32]

theorem job_roundtrip (x0 : U32) (x1 : U8) (x2 : U32) (x3 : U32) :
    (do let buf ← wire.job x0 x1 x2 x3; wire.unjob buf) = .ok (x0,x1,x2,x3) := by
  simp [wire.job,wire.unjob,Array.index_usize,lift]
  simp [parts4,be32]

theorem times_roundtrip (x0 : U64) (x1 : U64) :
    (do let buf ← wire.times x0 x1; wire.untimes buf) = .ok (x0,x1) := by
  simp [wire.times,wire.untimes,Array.index_usize,lift]
  simp [parts8,be64]

theorem packet_roundtrip (x0 : U32) (x1 : U32) (x2 : U32) (x3 : U32) :
    (do let buf ← wire.packet x0 x1 x2 x3; wire.unpacket buf) = .ok (x0,x1,x2,x3) := by
  simp [wire.packet,wire.unpacket,Array.index_usize,lift]
  simp [parts4,be32]

theorem snapshot_roundtrip (x0 : U32) (x1 : U64) (x2 : U64) :
    (do let buf ← wire.snapshot x0 x1 x2; wire.unsnapshot buf) = .ok (x0,x1,x2) := by
  simp [wire.snapshot,wire.unsnapshot,Array.index_usize,lift]
  simp [parts4,be32,parts8,be64]

theorem length_roundtrip (x0 : U32) :
    (do let buf ← wire.length x0; wire.unlength buf) = .ok (x0) := by
  simp [wire.length,wire.unlength,Array.index_usize,lift]
  simp [parts4,be32]


theorem admission (op : U8) (b : U64) (member empty : Bool) :
    wire.route op b member empty = .ok true ↔
      member ∧ b ≠ 0#u64 ∧ (op = 2#u8 ∨ (empty ∧ (op = 1#u8 ∨ op = 3#u8))) := by
  simp [wire.route,and_assoc]

theorem response_valid (op ack : U8) (b h l : U64) (empty : Bool) :
    wire.valid_reply op b ack h l empty = .ok true ↔
    l ≤ h ∧ ((empty ∧ ack = 0#u8) ∨
      (ack = 1#u8 ∧ h = b ∧ ((op = 1#u8 ∧ l < b ∧ (l ≠ 0#u64 ∨ empty)) ∨
        ((op = 2#u8 ∨ op = 3#u8) ∧ l = b ∧ empty)))) := by
  simp [wire.valid_reply,and_assoc]

theorem worker_valid (reply : Bool) (magic epoch : U32) :
    wire.valid_worker reply magic epoch = .ok true ↔
    epoch ≠ 0#u32 ∧ magic = (if reply then 1095905329#u32 else 1095839793#u32) := by
  cases reply <;> simp [wire.valid_worker]

theorem restore (m : U32) (h l : U64) (empty identity intact : Bool) :
    wire.recovery m h l empty identity intact = .ok true ↔
    m = 1364209713#u32 ∧ l ≤ h ∧ (l ≠ 0#u64 ∨ empty) ∧ identity ∧ intact := by
  simp [wire.recovery,and_assoc]

theorem change (h l n a : U64) :
    wire.changes h l n a = .ok (decide ((h,l) ≠ (n,a)),decide (l ≠ a)) := by
  simp [wire.changes]
  grind

theorem mirror (x : U8) : (do let y ← wire.mirror x; wire.mirror y) = .ok x := by
  simp [wire.mirror]
  apply UScalar.eq_of_val_eq
  change (~~~ (~~~ x.bv)).toNat = x.bv.toNat
  simp

theorem aligned (n : U32) :
    wire.size_ok n = .ok true ↔ n.val ≤ 1900544 ∧ n.val % 29 = 0 := by
  simp [wire.size_ok,HMod.hMod,UScalar.rem]
  intro _
  have eq (a b : U32) : a = b ↔ a.val = b.val :=
    ⟨fun e => congrArg UScalar.val e,fun e => UScalar.eq_of_val_eq e⟩
  rw [eq]
  change (n.bv % 29#32).toNat = 0 ↔ n.bv.toNat % 29 = 0
  simp

end Aeneas.Concurrent.Replica.Wire
