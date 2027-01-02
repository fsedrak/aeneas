import Aeneas.Concurrent.StreamEndToEnd
open Aeneas.Std Aeneas.Concurrent.Monitor extracted_stream

example : ∃ out, Reports 1 1 [7#u32,7#u32,0#u32] out :=
  successful (by decide) (by decide) _

example (jobs : List U32) : ∃ out, Reports 64 1 jobs out :=
  successful (by decide) (by decide) _

example (s : State U32) : ¬ Run 0 4 [] s := by simp [Run]
example (s : State U32) : ¬ Run 4 0 [] s := by simp [Run]

-- Capacity one. The first worker is still busy when the second ticket
-- is admitted. Close precedes the second take and completion order reverses.
example : Reports 2 1 [1#u32,2#u32] [2#u32,1#u32] := by
  let a : View U32 := {todo := [1#u32,2#u32]}
  let b := a.put 1#u32 [2#u32]
  let c := b.take 1#u32 []
  let d := c.put 2#u32 []
  let e := d.shut.take 2#u32 []
  let f := e.finish 2#u32 [] [1#u32]
  let g := (f.finish 1#u32 [] []).join
  have initialModel : Model 2 1 a.todo a := .start
  have one : Model 2 1 a.todo b := .send _ _ initialModel rfl rfl (by decide)
  have busy : Model 2 1 a.todo c := .take _ _ one rfl (by decide)
  have full : Model 2 1 a.todo d := .send _ _ busy rfl rfl (by decide)
  have both : Model 2 1 a.todo e :=
    .take _ _ (.close full rfl rfl) rfl (by decide)
  have second : Model 2 1 a.todo f := .finish _ [] _ both rfl
  have last : Model 2 1 a.todo g :=
    .join (.finish 1#u32 [] [] second rfl) rfl rfl rfl rfl
  obtain ⟨w,h⟩ := (prefixes (by decide) (by decide) g).mpr last
  exact ⟨⟨g,w⟩,h,rfl,rfl⟩

-- A producer waiting on a full queue cannot prevent a consumer from taking.
def full : View Nat := (initial [3,4]).view.put 3 [4]

example : Runs fifo Eq 1 1 [3,4] ⟨full,{writer := true}⟩ := by
  have sent : Runs fifo Eq 1 1 [3,4] ⟨full,{}⟩ :=
    .fire .start (.send _ _ 3 [4] rfl rfl rfl (by simp [Guard.blocks,fifo]))
  exact .pause sent (.writer _ (by simp [full,initial,View.put]) rfl rfl)

example : Fire fifo Eq 1 1 ⟨full,{writer := true}⟩ ⟨full.take 3 [],{}⟩ :=
  .take _ _ 3 [] rfl (by decide) (by simp [fifo,Guard.blocks,full,initial,View.put])

-- A missing close broadcast permits a real stuck state in the monitor semantics.
def broken : Policy := {fifo with onClose := false}
def empty : View Nat := {todo := []}
def asleep : Sleep := {readers := 1}

example : decode {program with shutdown := [.lock,.unwrap,.seal,.unlock]} = some broken := by rfl

theorem missed_wake : Runs broken Eq 1 1 [] ⟨empty.shut,asleep⟩ := by
  have parked : Runs broken Eq 1 1 [] ⟨empty,asleep⟩ :=
    .pause .start (.reader _ (by decide) ⟨rfl,rfl⟩)
  exact .fire parked (.close _ _ rfl rfl rfl)

theorem stuck : ¬ ∃ t, Fire broken Eq 1 1 ⟨empty.shut,asleep⟩ t := by
  rintro ⟨_,f⟩
  cases f <;> simp_all [empty,View.shut,asleep]

example : Fire fifo Eq 1 1 ⟨empty,asleep⟩ ⟨empty.shut,{}⟩ :=
  .close _ _ rfl rfl rfl

example : decode {program with consumer := [.receive,.process]} = none := by rfl

#print axioms extracted_stream.prefixes
#print axioms extracted_stream.verified
#print axioms extracted_stream.safety
#print axioms extracted_stream.after_close
#print axioms extracted_stream.fifo_order
#print axioms extracted_stream.deadlock_free
#print axioms extracted_stream.successful
#print axioms extracted_stream.fair_completion
#print axioms Aeneas.Concurrent.Monitor.waiting
#print axioms Aeneas.Concurrent.Monitor.decreases
#print axioms missed_wake
#print axioms stuck
