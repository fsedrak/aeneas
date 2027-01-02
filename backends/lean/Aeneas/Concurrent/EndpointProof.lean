module
public import Aeneas.Concurrent.CliProof
@[expose] public section
open Aeneas.Std
namespace Aeneas.Concurrent.Replica.Client.CLI

private theorem witness {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ x, m = .ok x ∧ P x := by
  cases m <;> simp_all [WP.spec_vis]


def starts (s : Bytes) (b : U8) := decide (s.val.head? = some b)

theorem starts_eq (s : Bytes) (b : U8) : cli.starts s b = .ok (starts s b) := by
  simp [cli.starts,pop_eq,starts]
  cases s.val.head? <;> simp

def octet (s : Bytes) (d : U8) : Option (U8 × Bytes) := do
  let (n,t) ← num s d
  guard (n.val ≤ 255)
  match consume s [48#u8] with
  | none => return (UScalar.cast .U8 n,t)
  | some u =>
    guard (starts u d)
    return (UScalar.cast .U8 n,t)

theorem octet_eq (s : Bytes) (d : U8) : cli.octet s d = .ok (octet s d) := by
  simp [cli.octet,num_eq,strip_eq,starts_eq,lift,octet,guard]
  cases num s d with
  | none => rfl
  | some p =>
    obtain ⟨n,t⟩ := p
    by_cases h : 255 < n.val
    · simp [h,Nat.not_le.mpr h]
    · simp [h,Nat.le_of_not_gt h]
      cases consume s [48#u8] <;> simp
      split <;> rfl

def ipv4 (s : Bytes) (d : U8) : Option (U32 × Bytes) := do
  let (a,t) ← octet s 46#u8
  let (b,u) ← octet t 46#u8
  let (c,w) ← octet u 46#u8
  let (e,z) ← octet w d
  return (core.num.U32.from_be_bytes (Std.Array.make 4#usize [a,b,c,e]),z)

theorem ipv4_eq (s : Bytes) (d : U8) : cli.ipv4 s d = .ok (ipv4 s d) := by
  simp [cli.ipv4,ipv4,octet_eq,lift]
  rcases octet s 46#u8 with _ | ⟨a,t⟩ <;> simp
  rcases octet t 46#u8 with _ | ⟨b,u⟩ <;> simp
  rcases octet u 46#u8 with _ | ⟨c,w⟩ <;> simp
  rcases octet w d with _ | ⟨e,z⟩ <;> simp

def nibble (b : U8) : U16 := UScalar.cast .U16 (b &&& 15#u8)
def alpha (c : U8) : U16 := UScalar.ofNat ((nibble c).val + 9) (by
  change _ ≤ 65535
  have h : (c &&& 15#u8).val < 256 := (c &&& 15#u8).hmax
  unfold nibble
  simp at h ⊢
  grind)

def hex (b : U8) : Option U16 :=
  let c := b ||| 32#u8
  if 48 ≤ b.val ∧ b.val ≤ 57 then some (nibble b)
  else if 97 ≤ c.val ∧ c.val ≤ 102 then some (alpha c) else none

theorem hex_eq (b : U8) : cli.hex b = .ok (hex b) := by
  let c := b ||| 32#u8
  obtain ⟨n,h,e⟩ := witness (UScalar.add_spec (x := nibble c) (y := 9#u16)
    (by unfold nibble; simp; agrind))
  have he : n = alpha c := by
    unfold alpha
    simp at e
    agrind
  unfold nibble c at *
  rw [he] at h
  simp [cli.hex,hex,lift,nibble,h]
  repeat' first | rfl | split

theorem shift4 (n : U16) : n <<< 4#i32 = Result.ok (⟨n.bv.shiftLeft 4⟩ : U16) := by rfl

def firstByte (s : Bytes) := s.val.head?.map (·,tail s)
def extend (p : U16 × Bytes) : U16 × Bytes :=
  match firstByte p.2 with
  | none => p
  | some (b,t) => match hex b with
    | none => p
    | some x => ((⟨p.1.bv.shiftLeft 4⟩ : U16) ||| x,t)

theorem extend_eq (n : U16) (s : Bytes) :
    cli.extend n s = .ok (extend (n,s)) := by
  simp [cli.extend,pop_eq,hex_eq,shift4,lift,extend,firstByte]
  cases s.val.head? with
  | none => rfl
  | some b => simp; cases hex b <;> rfl

def hextet (s : Bytes) : Option (U16 × Bytes) := do
  let (b,t) ← firstByte s
  let n ← hex b
  return extend (extend (extend (n,t)))

theorem hextet_eq (s : Bytes) : cli.hextet s = .ok (hextet s) := by
  simp [cli.hextet,pop_eq,hex_eq,extend_eq,hextet,firstByte]
  cases s.val.head? with
  | none => rfl
  | some b =>
    simp
    cases hex b with
    | none => rfl
    | some n =>
      simp
      rcases extend (n,tail s) with ⟨v,t⟩
      simp
      rcases extend (v,t) with ⟨w,u⟩
      simp
      cases extend (w,u); rfl

def shift (x : U128) : U128 := ⟨x.bv.shiftLeft 16⟩
theorem shift_eq (n : U128) : n <<< 16#i32 = Result.ok (shift n) := by rfl
def upper (v : U32) : U32 := ⟨v.bv.ushiftRight 16⟩
theorem upper_eq (n : U32) : n >>> 16#i32 = Result.ok (upper n) := by rfl

def put (l r : U128) (gap : Bool) (x : U16) (m : cli.Mode) (s : Bytes) : cli.State :=
  let y := UScalar.cast .U128 x
  if gap then ⟨shift l,shift r ||| y,true,m,s⟩ else ⟨shift l ||| y,r,false,m,s⟩

theorem put_eq (l r : U128) (gap : Bool) (x : U16) (m : cli.Mode) (s : Bytes) :
    cli.put l r gap x m s = .ok (put l r gap x m s) := by
  cases gap <;> simp [cli.put,put,lift,shift_eq]

def component (l r : U128) (gap : Bool) (s : Bytes) (stop : U8) : Option cli.State := do
  let (x,t) ← hextet s
  if starts t 46#u8 then
    let (v,u) ← ipv4 s stop
    return put l r gap (UScalar.cast .U16 (upper v)) (.Low (UScalar.cast .U16 v)) u
  else return put l r gap x .Next t

theorem component_eq (l r : U128) (gap : Bool) (s : Bytes) (stop : U8) :
    cli.component l r gap s stop = .ok (component l r gap s stop) := by
  simp [cli.component,component,hextet_eq,ipv4_eq,put_eq,starts_eq,upper_eq,lift]
  rcases hextet s with _ | ⟨x,t⟩ <;> simp
  cases starts t 46#u8 <;> simp
  rcases ipv4 s stop with _ | ⟨v,u⟩ <;> rfl

def colon (s : Bytes) := consume s [58#u8]
def gapAt (s : Bytes) := (colon s).bind colon

theorem double_eq (s : Bytes) : cli.double s = .ok (gapAt s) := by
  simp [cli.double,gapAt,colon,lift,strip_eq]
  cases consume s [58#u8] <;> rfl

/-- Each pass consumes one of eight slots. A gap shifts the high words
left without changing the low words. An IPv4 suffix needs two slots. -/
def slot (stop : U8) (st : Option cli.State) : Option cli.State := do
  let ⟨l,r,g,m,s⟩ ← st
  match m with
  | .Low v => return put l r g v .Finished s
  | .Finished => if g then some ⟨shift l,r,true,.Finished,s⟩ else none
  | _ =>
    if g && starts s stop then some ⟨shift l,r,true,.Next,s⟩
    else match (if g then none else gapAt s) with
    | some t => some ⟨shift l,r,true,.First,t⟩
    | none =>
      let t ← match m with
        | .First => some s
        | _ => colon s
      component l r g t stop

theorem slot_eq (stop : U8) (st : Option cli.State) :
    cli.slot st stop = .ok (slot stop st) := by
  rcases st with _ | ⟨l,r,g,m,s⟩
  · rfl
  cases m <;> cases g <;>
    simp [cli.slot,slot,starts_eq,double_eq,component_eq,put_eq,shift_eq,lift,strip_eq,colon]
  all_goals cases gapAt s <;> cases consume s [58#u8] <;> cases starts s stop <;> rfl

def eight (s : Bytes) (stop : U8) :=
  let f := slot stop
  let x := some (cli.State.mk 0#u128 0#u128 false .First s)
  f (f (f (f (f (f (f (f x)))))))

def ipv6 (s : Bytes) (stop : U8) : Option (U128 × Bytes) := do
  let st ← eight s stop
  let bits := st.left ||| st.right
  match st.mode with
  | .Low _ => none
  | .Finished => some (bits,st.s)
  | _ =>
    let (b,t) ← firstByte st.s
    guard (b = stop)
    return (bits,t)

theorem ipv6_eq (s : Bytes) (stop : U8) : cli.ipv6 s stop = .ok (ipv6 s stop) := by
  simp [cli.ipv6,ipv6,slot_eq,pop_eq,lift,firstByte,guard]
  dsimp [eight]
  rcases slot stop (slot stop (slot stop (slot stop (slot stop (slot stop (slot stop
    (slot stop (some ⟨0#u128,0#u128,false,.First,s⟩)))))))) with _ | ⟨l,r,g,m,t⟩
  · rfl
  cases m <;> simp
  all_goals cases t.val.head? <;> simp
  all_goals split <;> rfl

def host (s : Bytes) : Option (Bool × U128 × U32 × Bytes) := do
  match consume s [91#u8] with
  | none =>
    let (v,t) ← ipv4 s 58#u8
    return (false,UScalar.cast .U128 v,0#u32,t)
  | some t =>
    match ipv6 t 93#u8 with
    | some (v,u) => return (true,v,0#u32,← colon u)
    | none =>
      let (v,u) ← ipv6 t 37#u8
      let (scope,w) ← small u 93#u8
      return (true,v,scope,← colon w)

theorem host_eq (s : Bytes) : cli.host s = .ok (host s) := by
  simp [cli.host,host,strip_eq,ipv4_eq,ipv6_eq,small_eq,lift,colon]
  cases consume s [91#u8] with
  | none => rcases ipv4 s 58#u8 with _ | ⟨v,t⟩ <;> rfl
  | some t =>
    simp
    rcases ipv6 t 93#u8 with _ | ⟨v,u⟩ <;> simp
    · rcases ipv6 t 37#u8 with _ | ⟨v,u⟩ <;> simp
      rcases small u 93#u8 with _ | ⟨a,w⟩ <;> simp
      cases consume w [58#u8] <;> rfl
    · cases consume u [58#u8] <;> rfl

def endpoint (s : Bytes) (d : U8) : Option (cli.Address × Bytes) := do
  let (v6,bits,scope,t) ← host s
  let (port,u) ← num t d
  guard (port.val ≤ 65535)
  return (⟨v6,bits,scope,UScalar.cast .U16 port⟩,u)

theorem endpoint_eq (s : Bytes) (d : U8) :
    cli.endpoint s d = .ok (endpoint s d) := by
  simp [cli.endpoint,endpoint,host_eq,num_eq,lift,guard]
  rcases host s with _ | ⟨f,b,c,t⟩ <;> simp
  rcases num t d with _ | ⟨p,u⟩ <;> simp
  split <;> split <;> first | rfl | grind

abbrev Group3 := cli.Address × cli.Address × cli.Address

def usable (a : cli.Address) := a.bits != 0#u128 && a.port != 0#u16

def same (a b : cli.Address) :=
  a.v6 == b.v6 && a.bits == b.bits && a.scope == b.scope && a.port == b.port

def peers (s : Bytes) : Option Group3 := do
  let (a,t) ← endpoint s 44#u8
  let (b,u) ← endpoint t 44#u8
  let (c,_) ← endpoint u 0#u8
  guard (usable a && usable b && usable c)
  guard (!(same a b || same a c || same b c))
  return (a,b,c)

theorem peers_eq (s : Bytes) : cli.peers s = .ok (peers s) := by
  simp [cli.peers,peers,endpoint_eq,cli.usable,cli.same,usable,same,guard]
  rcases endpoint s 44#u8 with _ | ⟨a,t⟩ <;> simp
  rcases endpoint t 44#u8 with _ | ⟨b,u⟩ <;> simp
  rcases endpoint u 0#u8 with _ | ⟨c,w⟩ <;> simp
  repeat' first | rfl | split
  all_goals grind

def route (g : Group3) (i : U8) :=
  if i = 0#u8 then some g.1 else if i = 1#u8 then some g.2.1
  else if i = 2#u8 then some g.2.2 else none

theorem route_eq (g : Group3) (i : U8) : cli.route g i = .ok (route g i) := by
  rcases g with ⟨a,b,c⟩
  unfold cli.route route
  split
  · rfl
  · rfl
  · rfl
  · rename_i _ h0 h1 h2
    change i ≠ 0#u8 at h0
    change i ≠ 1#u8 at h1
    change i ≠ 2#u8 at h2
    simp [h0,h1,h2]

def plan (addr : Bytes) (q : cli.Request) : Option cli.Plan := do
  match q with
  | .Get true k => return .Retry (← peers addr) k none
  | .Submit true k v => return .Retry (← peers addr) k (some v)
  | _ =>
    let (a,_) ← endpoint addr 0#u8
    let (op,k,v) := packet q
    return .Once a op k v

theorem dispatch_eq (verb : Bytes) (argc : Usize) (addr id value : Bytes) :
    cli.dispatch verb argc addr id value =
      .ok ((request verb argc id value).bind (plan addr)) := by
  simp [cli.dispatch,request_eq,endpoint_eq,cli.data,peers_eq,fields_eq]
  cases request verb argc id value with
  | none => rfl
  | some q =>
    cases q with
    | Status =>
      simp [plan,packet]
      rcases endpoint addr 0#u8 with _ | ⟨a,t⟩ <;> rfl
    | Get r k | Submit r k v =>
      cases r <;> simp [plan,packet,fields]
      · rcases endpoint addr 0#u8 with _ | ⟨a,t⟩ <;> rfl
      · cases peers addr <;> rfl

end Aeneas.Concurrent.Replica.Client.CLI
