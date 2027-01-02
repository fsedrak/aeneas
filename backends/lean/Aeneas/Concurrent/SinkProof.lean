module
public import Aeneas.Concurrent.Bindings
public import Aeneas.Concurrent.ConsoleProof
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica.Client.CLI.Concrete

abbrev V := alloc.vec.Vec U8
def sink := bindings.alloc.vec.VecU8.Insts.BindingsCliSink

def emit (s : V) (bs : Line) : Result V :=
  if h : (s.val ++ bs).length ≤ Usize.max then .ok (alloc.vec.Vec.from (s.val ++ bs) h)
  else .fail .maximumSizeExceeded

theorem emit_append (s : V) (xs ys : Line) :
    (do let t ← emit s xs; emit t ys) = emit s (xs ++ ys) := by
  unfold emit
  simp
  split <;> simp
  all_goals grind

theorem emit_nil (s : V) : emit s [] = .ok s := by
  have h := s.slice.length_ineq
  have hs : s.val.length ≤ Usize.max := h
  simp [emit,hs]

theorem push (s : V) (b : U8) : sink.byte s b = emit s [b] := by
  unfold sink
  change alloc.vec.Vec.push s b = _
  simp [alloc.vec.Vec.push,emit]
  split <;> split <;> first | rfl | agrind

theorem text (s : V) (a : Bytes) : cli.text sink s a = emit s a.val := by
  generalize hs : a.val = xs
  induction xs generalizing s a with
  | nil =>
    unfold cli.text cli.text_loop
    rw [loop]
    simp [cli.text_loop.body,pop_eq,hs,emit_nil]
  | cons b bs ih =>
    have recEq := fun v => ih v (tail a) (by simp [tail,hs])
    unfold cli.text cli.text_loop at *
    rw [loop]
    simp [cli.text_loop.body,pop_eq,hs,push] at recEq ⊢
    simp only [recEq]
    simpa using emit_append s [b] bs

private theorem witness {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all [WP.spec_vis]


theorem decimal_eq (out : V) (n : U64) :
    cli.decimal sink out n = emit out (digits n.val) := by
  obtain ⟨q,hq,eq⟩ := UScalar.div_spec n (y := 10#u64) (by decide)
  obtain ⟨r,hr,er⟩ := witness (UScalar.rem_spec n (y := 10#u64) (by decide))
  simp at eq er
  have rm : r.val < 10 := by rw [er]; exact Nat.mod_lt _ (by decide)
  have cast : (UScalar.cast .U8 r).val = r.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; exact Nat.lt_trans rm (by decide)
  obtain ⟨b,hb,eb⟩ := witness (UScalar.add_spec (x := 48#u8) (y := UScalar.cast .U8 r)
    (by simp [cast]; agrind))
  have digit : b = units n.val := by
    simp [cast] at eb
    unfold units
    agrind
  rw [cli.decimal,digits]
  by_cases h : 10 ≤ n.val
  · have recEq := decimal_eq out q
    rw [eq] at recEq
    simp [hq,hr,hb,digit,h,lift,recEq,push,emit_append]
  · simp [hr,hb,digit,h,lift,push]
termination_by n.val
decreasing_by rw [eq]; apply Nat.div_lt_self <;> grind

theorem field_eq (s : V) (n : U64) :
    cli.field sink s n = emit s ([32#u8] ++ digits n.val) := by
  simp [cli.field,push,decimal_eq,emit_append]


theorem row_eq (s : V) (k v g : U32) (d : Bool) :
    cli.row_line sink s k v g d = emit s (rowBytes k v g d) := by
  cases d <;> simp [cli.row_line,text,field_eq,rowBytes,lift,emit_append,
    show ascii "OK " = [79#u8,75#u8,32#u8] by rfl,
    show ascii " true\n" = [32#u8,116#u8,114#u8,117#u8,101#u8,10#u8] by rfl,
    show ascii " false\n" = [32#u8,102#u8,97#u8,108#u8,115#u8,101#u8,10#u8] by rfl]

theorem stored (s : V) (k v : U32) :
    cli.stored sink s k v = emit s (storedBytes k v) := by
  simp [cli.stored,text,field_eq,push,storedBytes,lift,emit_append,
    show ascii "STORED " = [83#u8,84#u8,79#u8,82#u8,69#u8,68#u8,32#u8] by rfl]

theorem join (s : V) (xs ys : Line) :
    (do let t ← emit s xs; let u ← emit t ys; Result.ok (0#u8,u)) =
    (do let u ← emit s (xs ++ ys); Result.ok (0#u8,u)) := by
  rw [← emit_append]
  simp
  rfl

theorem display (s : V) (r : cli.Response) :
    cli.display sink s r =
      (do let v ← emit s (printed r); Result.ok (exitCode r,v)) := by
  cases r with
  | Status b h l n =>
    cases b <;> simp [cli.display,text,field_eq,push,exitCode,printed,lift,
      show ascii "leader " = [108#u8,101#u8,97#u8,100#u8,101#u8,114#u8,32#u8] by rfl,
    show ascii "follower " = [102#u8,111#u8,108#u8,108#u8,111#u8,119#u8,101#u8,114#u8,32#u8] by rfl]
    all_goals
      have merge := fun (u : V) (xs ys : Line) => join u xs ys
      simp only [bind_tc_eq] at merge ⊢
      simp [merge]
  | NoQuorum | Absent => simp [cli.display,text,exitCode,printed,lift]; rfl
  | Found k v g d => simp [cli.display,row_eq,exitCode,printed]

theorem digits_bound (n : Nat) (k : Nat) (h : n < 10^(k+1)) :
    (digits n).length ≤ k+1 := by
  induction k generalizing n with
  | zero => rw [digits]; simp at h; simp [Nat.not_le.mpr h]
  | succ k ih =>
    rw [digits]
    split
    · have lt : n / 10 < 10^(k+1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
        simpa [pow_succ] using h
      simpa using ih (n/10) lt
    · simp

theorem short64 (n : U64) : (digits n.val).length ≤ 20 :=
  digits_bound n.val 19 (Nat.lt_trans n.hmax (by decide))

theorem short32 (n : U32) : (digits n.val).length ≤ 10 :=
  digits_bound n.val 9 (Nat.lt_trans n.hmax (by decide))

theorem printed_bound (r : cli.Response) : (printed r).length ≤ 80 := by
  cases r with
  | Found i x t b =>
    have := short32 i
    have := short32 x
    have := short32 t
    cases b <;> simp [printed,rowBytes,ascii] <;> grind
  | Status b h l n =>
    have := short64 h
    have := short64 l
    have := short64 n
    cases b <;> simp [printed,ascii] <;> grind
  | NoQuorum | Absent => decide

theorem output_bound (o : retry.Output) : (output o).length ≤ 80 := by
  cases o with
  | Stored i x =>
    have := short32 i
    have := short32 x
    simp [output,storedBytes,ascii]
    grind
  | Row i x t d => exact printed_bound (.Found i x t d)
  | Absent => decide

abbrev empty := alloc.vec.Vec.new U8

theorem fits (bs : Line) (h : bs.length ≤ 80) :
    ∃ v, emit empty bs = .ok v ∧ v.val = bs := by
  have bound : bs.length ≤ Usize.max := by agrind
  simp [emit,empty,bound]

end Aeneas.Concurrent.Replica.Client.CLI.Concrete
