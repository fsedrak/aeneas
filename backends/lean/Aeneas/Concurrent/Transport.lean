module
public import Aeneas.Concurrent.WireProof
public import Aeneas.Concurrent.Timed
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica.Transport
open extracted_replica Driver

def inbound (valid : Bool) := path (fun _ => valid) handle_rpc
def outbound (sent received valid : Bool) := path (fun op => match op with
  | .send_request => sent | .receive_reply => received | .valid_header => valid
  | _ => false) exchange

theorem server (valid : Bool) :
    inbound valid =
      (if valid then [.admitted,.process_vote,.send_reply] else [.admitted],.done) := by
  cases valid <;> rfl

theorem client_gate (sent received valid : Bool) :
    Effect.read_payload ∈ (outbound sent received valid).1 ↔ sent ∧ received ∧ valid := by
  cases sent <;> cases received <;> cases valid <;> decide

theorem classified (op : U8) (b h l : U64) :
    wire.action op b h l = .ok
      (decide (op = 1#u8 ∨ op = 2#u8),decide (op = 1#u8),
       decide (op = 3#u8 ∧ b ≠ 0#u64 ∧ b = h ∧ b = l)) := by
  simp [wire.action,Bool.and_assoc]
  apply Bool.eq_iff_iff.mpr
  simp

/-- A rename becomes durable at the parent directory barrier. A power
loss in the intervening window can expose either complete image. -/
inductive Stage where
  | old | created | written | synced | renamed | committed | invalid
  deriving DecidableEq

def advance : Stage → Effect → Stage
  | .old,.create_pending => .created
  | .created,.write_pending => .written
  | .written,.sync_pending => .synced
  | .synced,.replace_vote => .renamed
  | .renamed,.sync_parent => .committed
  | _,_ => .invalid

def writes := (path (fun _ => true) flush).1.takeWhile (· != .mark_durable)
def afterCut (n : Nat) := (writes.take n).foldl advance Stage.old

theorem barriers :
    writes = [.create_pending,.write_pending,.sync_pending,.replace_vote,.sync_parent] ∧
    writes.foldl advance Stage.old = .committed := ⟨rfl,rfl⟩

def reboot {α : Type} (old new : α) (renameSurvives : Bool) : Stage → Option α
  | .invalid => none
  | .committed => some new
  | .renamed => some (if renameSurvives then new else old)
  | _ => some old

theorem crash_atomic {α : Type} (old new : α) (renameSurvives : Bool) (n : Nat) :
    reboot old new renameSurvives (afterCut n) =
      some (if 5 ≤ n ∨ (4 ≤ n ∧ renameSurvives) then new else old) := by
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | 4 => cases renameSurvives <;> rfl
  | k+5 =>
    have le : writes.length ≤ k+5 := by rw [barriers.1]; simp
    simp [afterCut,List.take_of_length_le le,barriers.2,reboot]

structure Image where
  high : U64
  last : U64
  log : List U8

def save (old : Image) (log : List U8) (h l : U64) : Result (Option Image) := do
  let (changed,replace) ← wire.changes old.high old.last h l
  if changed then
    .ok (reboot old ⟨h,l,if replace then log else old.log⟩ false
      (writes.foldl advance Stage.old))
  else .ok (some old)

theorem durable (old : Image) (log : List U8) (h l : U64) :
    save old log h l =
      .ok (some ⟨h,l,if old.last = l then old.log else log⟩) := by
  simp [save,Wire.change,barriers.2,reboot]
  by_cases hl : old.last = l
  · subst l
    by_cases hh : old.high = h
    · subst h; simp
    · simp [show old.high.val ≠ h.val from fun e => hh (UScalar.eq_of_val_eq e)]
  · simp [hl,show old.last.val ≠ l.val from fun e => hl (UScalar.eq_of_val_eq e)]

/-- A negative vote leaves the entire old snapshot untouched. -/
theorem rejected (p : Bool) (b : U64) (old : Image) (payload : List U8)
    (no : ¬model.allow p b old.high old.last) :
    let a := answer p b old.high old.last
    a.2.2 = false ∧ save old payload a.1 a.2.1 = .ok (some old) := by
  cases p <;> simp [model] at no <;> simp [answer,durable] <;> split <;> grind

end Aeneas.Concurrent.Replica.Transport
