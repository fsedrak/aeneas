module
public import Aeneas.Concurrent.Cli
public import Aeneas.Concurrent.ClientRefinement
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica.Client.CLI

abbrev Bytes := Slice U8

def tail (s : Bytes) : Bytes := Slice.from s.val.tail (by
  have h : s.val.length ≤ Usize.max := s.length_ineq
  simp
  grind)

theorem pop_eq (s : Bytes) :
    cli.pop s = .ok (s.val.head?.map (·, tail s)) := by
  cases h : s.val <;>
    simp [cli.pop,core.slice.Slice.is_empty,Slice.index_usize,core.slice.Slice.split_at,h,tail]

def consume (s : Bytes) : List U8 → Option Bytes
  | [] => some s
  | b::bs => if s.val.head? = some b then consume (tail s) bs else none

theorem strip_eq (s p : Bytes) : cli.strip s p = .ok (consume s p.val) := by
  generalize hp : p.val = xs
  induction xs generalizing s p with
  | nil => unfold cli.strip cli.strip_loop; rw [loop]; simp [cli.strip_loop.body,pop_eq,hp,consume]
  | cons b bs ih =>
    have recEq := ih (tail s) (tail p) (by simp [tail,hp])
    unfold cli.strip cli.strip_loop at *
    rw [loop]
    cases hs : s.val with
    | nil => simp [cli.strip_loop.body,pop_eq,hp,consume,hs]
    | cons a as' =>
      by_cases e : a.val = b.val
      · have he : a = b := by agrind
        simp [cli.strip_loop.body,pop_eq,hp,consume,hs,he]
        simpa [cli.strip_loop.body,pop_eq] using recEq
      · have he : a ≠ b := by grind
        simp [cli.strip_loop.body,pop_eq,hp,consume,hs,e,he]

theorem exact_eq (s p : Bytes) : cli.exact s p = .ok (decide (s.val = p.val)) := by
  simp [cli.exact,strip_eq,core.slice.Slice.is_empty]
  generalize p.val = xs
  induction xs generalizing s with
  | nil => simp [consume]
  | cons a as' ih =>
    cases hs : s.val with
    | nil => simp [consume,hs]
    | cons b bs =>
      by_cases h : b = a
      · simpa [consume,hs,h,show (tail s).val = bs by simp [tail,hs]] using ih (tail s)
      · simp [consume,hs,h]


def decimal (n : U64) (b : U8) : Option U64 :=
  let m := n.val * 10 + (b.val - 48)
  if b.val < 48 ∨ 57 < b.val then none
  else if h : m ≤ 18446744073709551615 then some (UScalar.ofNat m h) else none

private theorem valueOfSpec {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all [WP.spec_vis]

theorem digit_eq (n : U64) (b : U8) : cli.digit n b = .ok (decimal n b) := by
  simp [cli.digit,decimal,lift]
  split
  · simp_all
  split
  · simp_all
  obtain ⟨x,hx,ex⟩ := valueOfSpec (UScalar.mul_spec (x := UScalar.cast .U128 n) (y := 10#u128) (by simp; agrind))
  obtain ⟨y,hy,ey,_⟩ := valueOfSpec (UScalar.sub_spec (x := UScalar.cast .U128 b) (y := 48#u128) (by simp; agrind))
  simp at ex ey
  obtain ⟨z,hz,ez⟩ := valueOfSpec (UScalar.add_spec (x := x) (y := y) (by simp; agrind))
  simp [hx,hy,hz]
  simp [ex,ey] at ez
  split <;> split <;> simp_all [UScalar.cast_val_eq] <;> agrind

/-- A nonempty sequence of decimal digits followed by the specified byte.
Zero denotes end of input. Return the untouched suffix for the next field. -/
def scan (d : U8) (s : Bytes) (n : U64) (seen : Bool) : List U8 → Option (U64 × Bytes)
  | [] => if seen ∧ d = 0#u8 then some (n,s) else none
  | b::bs =>
    if d ≠ 0#u8 ∧ b = d then (if seen then some (n,tail s) else none)
    else match decimal n b with
      | none => none
      | some v => scan d (tail s) v true bs

theorem scan_eq (d : U8) (s : Bytes) (n : U64) (seen : Bool) :
    cli.number_loop s d n seen = .ok (scan d s n seen s.val) := by
  generalize hs : s.val = xs
  induction xs generalizing s n seen with
  | nil =>
    unfold cli.number_loop
    rw [loop]
    cases seen <;> by_cases h : d = 0#u8 <;>
      simp [cli.number_loop.body,pop_eq,hs,scan,h]
  | cons b bs ih =>
    have recEq := fun v => ih (tail s) v true (by simp [tail,hs])
    unfold cli.number_loop at *
    rw [loop]
    by_cases h : d = 0#u8 <;> by_cases e : b = d <;>
      cases hd : decimal n b
    all_goals
      try simp only [e,h] at hd
      simp [cli.number_loop.body,pop_eq,hs,scan,digit_eq,hd,h,e] at recEq ⊢
    all_goals first | apply recEq | (cases seen <;> simp)

def num (s : Bytes) (d : U8) := scan d s 0#u64 false s.val

def small (s : Bytes) (d : U8) : Option (U32 × Bytes) :=
  match num s d with
  | none => none
  | some (v,t) => if h : v.val ≤ 4294967295 then some (UScalar.ofNat v.val h,t) else none

theorem num_eq (s : Bytes) (d : U8) : cli.number s d = .ok (num s d) := scan_eq ..

theorem small_eq (s : Bytes) (d : U8) : cli.small s d = .ok (small s d) := by
  simp [cli.small,num_eq,small,lift]
  cases num s d with
  | none => rfl
  | some p =>
    obtain ⟨v,t⟩ := p
    simp
    split <;> split <;> simp_all <;> agrind

def ascii (s : String) : List U8 := s.toList.map fun c => UScalar.ofNat (c.toNat % 256) (by
  change _ ≤ 255
  have := Nat.mod_lt c.toNat (by decide : 0 < 256)
  grind)

def flag (s : Bytes) : Option Bool :=
  if s.val = ascii "true\n" then some true
  else if s.val = ascii "false\n" then some false else none

theorem flag_eq (s : Bytes) : cli.flag s = .ok (flag s) := by
  simp [cli.flag,lift,exact_eq,flag,
    show ascii "true\n" = [116#u8,114#u8,117#u8,101#u8,10#u8] by rfl,
    show ascii "false\n" = [102#u8,97#u8,108#u8,115#u8,101#u8,10#u8] by rfl]
  repeat' first | rfl | split

def unsigned (s : Bytes) := (small s 0#u8).map Prod.fst

def argument (s : Bytes) := unsigned ((consume s [43#u8]).getD s)

theorem unsigned_eq (s : Bytes) : cli.unsigned s = .ok (unsigned s) := by
  simp [cli.unsigned,unsigned,small_eq]
  cases small s 0#u8 <;> rfl

theorem argument_eq (s : Bytes) : cli.argument s = .ok (argument s) := by
  simp [cli.argument,lift,strip_eq,unsigned_eq,argument]
  cases consume s [43#u8] <;> rfl

def request (verb : Bytes) (argc : Usize) (id value : Bytes) : Option cli.Request :=
  if argc = 3#usize then
    if verb.val = ascii "status" then some .Status else none
  else match argument id with
    | none => none
    | some k =>
      if argc = 4#usize then
        if verb.val = ascii "get" then some (.Get false k)
        else if verb.val = ascii "retry-get" then some (.Get true k) else none
      else if argc = 5#usize then
        match argument value with
        | none => none
        | some v =>
          if verb.val = ascii "submit" then some (.Submit false k v)
          else if verb.val = ascii "retry-submit" then some (.Submit true k v) else none
      else none

theorem request_eq (verb : Bytes) (argc : Usize) (id value : Bytes) :
    cli.request verb argc id value = .ok (request verb argc id value) := by
  simp [cli.request,request,argument_eq,exact_eq,lift,
    show ascii "status" = [115#u8,116#u8,97#u8,116#u8,117#u8,115#u8] by rfl,
    show ascii "get" = [103#u8,101#u8,116#u8] by rfl,
    show ascii "retry-get" = [114#u8,101#u8,116#u8,114#u8,121#u8,45#u8,103#u8,101#u8,116#u8] by rfl,
    show ascii "submit" = [115#u8,117#u8,98#u8,109#u8,105#u8,116#u8] by rfl,
    show ascii "retry-submit" = [114#u8,101#u8,116#u8,114#u8,121#u8,45#u8,115#u8,117#u8,98#u8,109#u8,105#u8,116#u8] by rfl]
  cases argument id <;> cases argument value <;> simp
  repeat' first | rfl | split

def row (s : Bytes) (k : U32) : Option cli.Response := do
  let (id,t) ← small s 32#u8
  guard (id.val = k.val)
  let (v,u) ← small t 32#u8
  let (g,w) ← small u 32#u8
  return .Found id v g (← flag w)

theorem row_eq (s : Bytes) (k : U32) : cli.row s k = .ok (row s k) := by
  simp [cli.row,row,small_eq,flag_eq,guard]
  cases small s 32#u8 with
  | none => rfl
  | some p =>
    obtain ⟨id,t⟩ := p
    by_cases e : id.val = k.val <;> simp [e]
    cases small t 32#u8 with
    | none => rfl
    | some p =>
      obtain ⟨_,u⟩ := p
      simp
      cases small u 32#u8 with
      | none => rfl
      | some p =>
        obtain ⟨_,w⟩ := p
        simp
        cases flag w <;> rfl

def status (s : Bytes) (leader : Bool) : Option cli.Response := do
  let (h,t) ← num s 32#u8
  let (l,u) ← num t 32#u8
  let (n,w) ← num u 10#u8
  guard (w.val = [] ∧ l.val ≤ h.val ∧ n.val ≤ 65536)
  return .Status leader h l n

theorem status_eq (s : Bytes) (leader : Bool) :
    cli.status s leader = .ok (status s leader) := by
  simp [cli.status,status,num_eq,guard,core.slice.Slice.is_empty]
  cases num s 32#u8 with
  | none => rfl
  | some p =>
    obtain ⟨_,t⟩ := p
    simp
    cases num t 32#u8 with
    | none => rfl
    | some p =>
      obtain ⟨_,u⟩ := p
      simp
      cases num u 10#u8 with
      | none => rfl
      | some p =>
        obtain ⟨_,w⟩ := p
        simp
        repeat' first | rfl | split
        all_goals grind

def response (s : Bytes) (op : U8) (k : U32) : Option cli.Response :=
  if s.val.length > 256 then none
  else if op = 10#u8 then
    match consume s (ascii "leader ") with
    | some t => status t true
    | none => match consume s (ascii "follower ") with
      | some t => status t false
      | none => none
  else if op.val ≠ 11 ∧ op.val ≠ 12 then none
  else if s.val = ascii "NO_QUORUM\n" then some .NoQuorum
  else if s.val = ascii "ABSENT\n" then
    if op = 12#u8 then some .Absent else none
  else match consume s (ascii "OK ") with
    | some t => row t k
    | none => none

theorem response_eq (s : Bytes) (op : U8) (k : U32) :
    cli.response s op k = .ok (response s op k) := by
  simp [cli.response,response,lift,strip_eq,exact_eq,row_eq,status_eq,
    show ascii "leader " = [108#u8,101#u8,97#u8,100#u8,101#u8,114#u8,32#u8] by rfl,
    show ascii "follower " = [102#u8,111#u8,108#u8,108#u8,111#u8,119#u8,101#u8,114#u8,32#u8] by rfl,
    show ascii "NO_QUORUM\n" = [78#u8,79#u8,95#u8,81#u8,85#u8,79#u8,82#u8,85#u8,77#u8,10#u8] by rfl,
    show ascii "ABSENT\n" = [65#u8,66#u8,83#u8,69#u8,78#u8,84#u8,10#u8] by rfl,
    show ascii "OK " = [79#u8,75#u8,32#u8] by rfl]
  repeat' first | rfl | split
  all_goals grind only

def fields (k : U32) (cmd : Option U32) : U8 × U32 × U32 :=
  match cmd with
  | none => (12#u8,k,0#u32)
  | some v => (11#u8,k,v)

theorem fields_eq (k : U32) (cmd : Option U32) :
    cli.fields k cmd = .ok (fields k cmd) := by cases cmd <;> rfl

def packet : cli.Request → U8 × U32 × U32
  | .Status => (10#u8,0#u32,0#u32)
  | .Get _ k => fields k none
  | .Submit _ k v => fields k (some v)

def encode : cli.Request → Result (U8 × U32 × U32)
  | .Status => .ok (10#u8,0#u32,0#u32)
  | .Get _ k => cli.fields k none
  | .Submit _ k v => cli.fields k (some v)

theorem request_roundtrip (verb : Bytes) (argc : Usize) (id value : Bytes) :
    (do let some q ← cli.request verb argc id value | Result.ok none
        let (op,k,v) ← encode q
        let bytes ← wire.client op k v
        Result.ok (some (← wire.unclient bytes))) =
      .ok ((request verb argc id value).map packet) := by
  rw [request_eq]
  cases request verb argc id value with
  | none => simp
  | some q =>
    have e : encode q = .ok (packet q) := by cases q <;> rfl
    obtain ⟨op,k,v,h⟩ : ∃ op k v, packet q = (op,k,v) := ⟨_,_,_,rfl⟩
    simp [e,h]
    have rt := Wire.client_roundtrip op k v
    simpa using congrArg (fun x => x >>= fun y => Result.ok (some y)) rt

/-- The transport supplies either a complete response buffer or an I/O failure. -/
abbrev Transport (T : Type) := T → U8 → Std.Array U8 9#usize → Result (Option Bytes × T)

def classify : Option cli.Response → retry.Reply
  | some (.Found i v g d) => .Found i v g d
  | some .Absent => .Absent
  | _ => .Pending

variable {T : Type}

/-- A single RPC, with response bytes indexed by the transmitted request.
I/O errors and rejected inputs cannot produce a typed response. -/
def single (send : Std.Array U8 9#usize → Option Bytes)
    (verb : Bytes) (argc : Usize) (id value : Bytes) : Result (Option cli.Response) := do
  let req ← cli.request verb argc id value
  match req with
  | none => Result.ok none
  | some q => do
    let (op,k,v) ← encode q
    let bytes ← wire.client op k v
    match send bytes with
    | none => Result.ok none
    | some s => cli.response s op k

theorem single_eq (send : Std.Array U8 9#usize → Option Bytes)
    (verb : Bytes) (argc : Usize) (id value : Bytes) :
    single send verb argc id value =
      (match request verb argc id value with
       | none => .ok none
       | some q => do
         let (op,k,v) := packet q
         let bytes ← wire.client op k v
         Result.ok ((send bytes).bind fun s => response s op k)) := by
  simp [single,request_eq]
  cases request verb argc id value with
  | none => rfl
  | some q =>
    have e : encode q = .ok (packet q) := by cases q <;> rfl
    obtain ⟨op,k,v,h⟩ : ∃ op k v, packet q = (op,k,v) := ⟨_,_,_,rfl⟩
    simp [e,h,response_eq]
    congr 1
    funext bytes
    cases send bytes <;> rfl

def parsed (raw : Transport T) : retry.Exchange T where
  attempt state peer k cmd := do
    let (op,id,v) ← cli.fields k cmd
    let packetBytes ← wire.client op id v
    let (answer,next) ← raw state peer packetBytes
    match answer with
    | none => .ok (.Pending,next)
    | some s => do
      let r ← cli.response s op id
      .ok (classify r,next)

def modelNet (raw : Transport T) : retry.Exchange T where
  attempt state peer k cmd := do
    let (op,id,v) := fields k cmd
    let packetBytes ← wire.client op id v
    let (answer,next) ← raw state peer packetBytes
    match answer with
    | none => .ok (.Pending,next)
    | some s => .ok (classify (response s op id),next)

theorem parsed_eq (raw : Transport T) : parsed raw = modelNet raw := by
  unfold parsed modelNet
  congr 1
  funext state peer k cmd
  cases cmd <;> simp [fields_eq,fields,response_eq]

open Retry Aeneas.Concurrent.Durable

def retryRequest (k : U32) : Option U32 → cli.Request
  | none => .Get true k
  | some v => .Submit true k v

def execute (raw : Transport T) (state : T) (verb : Bytes) (argc : Usize) (id value : Bytes) :
    Result (Option (retry.Output × T)) := do
  let req ← cli.request verb argc id value
  match req with
  | some (.Get true k) => retry.run (parsed raw) state k none >>= fun r => Result.ok (some r)
  | some (.Submit true k v) => retry.run (parsed raw) state k (some v) >>= fun r => Result.ok (some r)
  | _ => Result.ok none

variable {h l : History} (g : Group h l)
variable {st : Nat → Ledger} {last : Nat} (e : Execution h st last)

include e in
theorem cli_end_to_end (raw : Transport T) {key : U32} {cmd : Option U32}
    (verb : Bytes) (argc : Usize) (id value : Bytes)
    (input : request verb argc id value = some (retryRequest key cmd))
    (s : Script (modelNet raw) key cmd) (op : U64) (recorded : Recorded s h op g)
    {polls : Nat → Driver.Sample} {start timeout live}
    (elect : Driver.Stable polls start timeout live)
    (window : ∀ n, start ≤ n → (polls n).leader → ∃ leader, Window s.trial n leader) :
    Atomic l ∧ op ∈ l.completed ∧ ∃ n k b, start ≤ n ∧ (polls n).leader ∧ k ≤ n+2 ∧
      b ∈ h.completed ∧ g.tag b = op ∧ Corresponds (disk h ((st last).logs b)) ∧
      execute raw (s.state 0) verb argc id value =
        .ok (some (visible (l.request op) (l.answer op),s.state (k+1))) ∧
      visible (l.request op) (l.answer op) =
        view key cmd (disk h ((st last).logs b) key) := by
  obtain ⟨a,m,n,k,b,lo,won,hi,done,tag,corr,out,eq⟩ :=
    client_end_to_end g e s op recorded elect window
  refine ⟨a,m,n,k,b,lo,won,hi,done,tag,corr,?_,eq⟩
  cases cmd <;> simp [execute,request_eq,input,retryRequest,parsed_eq,out]

end Aeneas.Concurrent.Replica.Client.CLI
