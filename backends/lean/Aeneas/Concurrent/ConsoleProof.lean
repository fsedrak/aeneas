module
public import Aeneas.Concurrent.CliProof
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica.Client.CLI

private theorem witness {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all [WP.spec_vis]

abbrev Line := List U8
def buffer : cli.Sink Line := ⟨fun s b => .ok (s ++ [b])⟩

theorem text_eq (out : Line) (s : Bytes) : cli.text buffer out s = .ok (out ++ s.val) := by
  generalize hs : s.val = xs
  induction xs generalizing out s with
  | nil =>
    unfold cli.text cli.text_loop
    rw [loop]
    simp [cli.text_loop.body,pop_eq,hs]
  | cons b bs ih =>
    have recEq := ih (out ++ [b]) (tail s) (by simp [tail,hs])
    unfold cli.text cli.text_loop at *
    rw [loop]
    simpa [cli.text_loop.body,pop_eq,hs,buffer] using recEq

def units (n : Nat) : U8 := UScalar.ofNat (48 + n % 10) (by
  change _ ≤ 255
  have := Nat.mod_lt n (by decide : 0 < 10)
  grind)

def digits (n : Nat) : Line :=
  (if 10 ≤ n then digits (n/10) else []) ++ [units n]
termination_by n
decreasing_by apply Nat.div_lt_self <;> grind

theorem byte_eq (s : Line) (b : U8) : buffer.byte s b = .ok (s ++ [b]) := rfl

theorem decimal_eq (out : Line) (n : U64) :
    cli.decimal buffer out n = .ok (out ++ digits n.val) := by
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
    simp [hq,hr,hb,digit,h,lift,recEq,byte_eq]
  · simp [hr,hb,digit,h,lift,buffer]
termination_by n.val
decreasing_by rw [eq]; apply Nat.div_lt_self <;> grind

theorem field_eq (s : Line) (n : U64) :
    cli.field buffer s n = .ok (s ++ [32#u8] ++ digits n.val) := by
  simp [cli.field,byte_eq,decimal_eq]

def rowBytes (k v g : U32) (d : Bool) : Line :=
  ascii "OK " ++ digits k.val ++ [32#u8] ++ digits v.val ++ [32#u8] ++ digits g.val ++
    (if d then ascii " true\n" else ascii " false\n")

theorem row_line_eq (s : Line) (k v g : U32) (d : Bool) :
    cli.row_line buffer s k v g d = .ok (s ++ rowBytes k v g d) := by
  cases d <;> simp [cli.row_line,text_eq,field_eq,rowBytes,lift,
    show ascii "OK " = [79#u8,75#u8,32#u8] by rfl,
    show ascii " true\n" = [32#u8,116#u8,114#u8,117#u8,101#u8,10#u8] by rfl,
    show ascii " false\n" = [32#u8,102#u8,97#u8,108#u8,115#u8,101#u8,10#u8] by rfl]

def printed : cli.Response → Line
  | .Absent => ascii "ABSENT\n"
  | .NoQuorum => ascii "NO_QUORUM\n"
  | .Found k v g d => rowBytes k v g d
  | .Status leader h l n =>
    (if leader then ascii "leader " else ascii "follower ") ++ digits h.val ++ [32#u8] ++
      digits l.val ++ [32#u8] ++ digits n.val ++ [10#u8]

def exitCode : cli.Response → U8
  | .NoQuorum => 3#u8
  | _ => 0#u8

theorem display_eq (s : Line) (r : cli.Response) :
    cli.display buffer s r = .ok (exitCode r,s ++ printed r) := by
  cases r with
  | Status b h l n =>
    cases b <;> simp [cli.display,text_eq,field_eq,byte_eq,exitCode,printed,lift,
      show ascii "leader " = [108#u8,101#u8,97#u8,100#u8,101#u8,114#u8,32#u8] by rfl,
    show ascii "follower " = [102#u8,111#u8,108#u8,108#u8,111#u8,119#u8,101#u8,114#u8,32#u8] by rfl]
  | NoQuorum | Absent => simp [cli.display,text_eq,exitCode,printed,lift]; rfl
  | Found k v g d => simp [cli.display,row_line_eq,exitCode,printed]

def storedBytes (k v : U32) := ascii "STORED " ++ digits k.val ++ [32#u8] ++ digits v.val ++ [10#u8]

theorem stored_eq (s : Line) (k v : U32) :
    cli.stored buffer s k v = .ok (s ++ storedBytes k v) := by
  simp [cli.stored,text_eq,field_eq,byte_eq,storedBytes,lift,
    show ascii "STORED " = [83#u8,84#u8,79#u8,82#u8,69#u8,68#u8,32#u8] by rfl]

def render : retry.Output → Result (U8 × Line)
  | .Stored k v => cli.stored buffer [] k v >>= fun out => Result.ok (0#u8,out)
  | .Absent => cli.display buffer [] .Absent
  | .Row k v g d => cli.display buffer [] (.Found k v g d)

def output : retry.Output → Line
  | .Stored k v => storedBytes k v
  | .Absent => ascii "ABSENT\n"
  | .Row k v g d => rowBytes k v g d

theorem render_eq (o : retry.Output) : render o = .ok (0#u8,output o) := by
  cases o <;> simp [render,stored_eq,display_eq,output,printed,exitCode]

end Aeneas.Concurrent.Replica.Client.CLI
