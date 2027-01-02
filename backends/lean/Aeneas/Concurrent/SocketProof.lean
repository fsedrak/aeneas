module
public import Aeneas.Concurrent.BridgeProof
@[expose] public section
open Aeneas.Std bindings
namespace Aeneas.Concurrent.Replica.Client.CLI.Concrete

theorem be128 (x : U128) :
    core.num.U128.from_be_bytes (core.num.U128.to_be_bytes x) = x := by
  obtain ⟨v⟩ := x
  simp only [UScalar.mk.injEq,core.num.U128.from_be_bytes,core.num.U128.to_be_bytes,
    BitVec.fromBEBytes,BitVec.toBEBytes]
  apply BitVec.eq_of_toNat_eq
  change Wire.value ((core.num.U128.to_be_bytes ⟨v⟩).val.map U8.bv).reverse = v.toNat
  simp [Function.comp_def,core.num.U128.to_be_bytes,BitVec.toBEBytes]
  unfold Wire.value
  rw [BitVec.fromLEBytes_toLEBytes (by decide : UScalarTy.U128.numBits % 8 = 0)]
  rfl

def decode : Socket → cli.Address
  | .V4 a => ⟨false,UScalar.cast .U128 (core.num.U32.from_be_bytes a.ip.octets),0#u32,a.port⟩
  | .V6 a => ⟨true,core.num.U128.from_be_bytes a.ip.octets,a.scope_id,a.port⟩

theorem v4_host (s : Bytes) (b : U128) (scope : U32) (t : Bytes)
    (h : host s = some (false,b,scope,t)) :
    ∃ x : U32, b = UScalar.cast .U128 x ∧ scope = 0#u32 := by
  unfold host at h
  cases he : consume s [91#u8] with
  | none =>
    rw [he] at h
    rcases hx : ipv4 s 58#u8 with _ | ⟨v,u⟩ <;> simp_all
    exact ⟨v,by grind⟩
  | some u =>
    rw [he] at h
    rcases hx : ipv6 u 93#u8 with _ | ⟨v,w⟩ <;> simp_all [Option.bind_eq_some_iff]

/-- No information is lost by the IPv4 cast for any parsed endpoint. -/
theorem endpoint_roundtrip (s : Bytes) (d : U8) (a : cli.Address) (t : Bytes)
    (h : cli.endpoint s d = .ok (some (a,t))) :
    (do let addr ← bridge.socket a; Result.ok (decode addr)) = .ok a := by
  rw [endpoint_eq] at h
  simp [endpoint,guard,Option.bind_eq_some_iff] at h
  rcases a with ⟨f,b,c,p⟩
  rw [socket_eq]
  cases f
  · simp [destination,decode,Wire.be32]
    rcases h with ⟨x,y,u,hx,n,_,_,he⟩ | ⟨x,y,u,_,n,_,_,he⟩
    · cases he
      obtain ⟨w,rfl,rfl⟩ := v4_host _ _ _ _ hx
      have cast : UScalar.cast .U32 (UScalar.cast .U128 w) = w := by
        apply UScalar.eq_of_val_eq
        simp [UScalar.cast_val_eq]
      rw [cast]
      exact ⟨rfl,rfl⟩
    · cases he
  · simp [destination,decode,be128]

end Aeneas.Concurrent.Replica.Client.CLI.Concrete
