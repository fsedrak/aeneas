module
public import Aeneas.Concurrent.Framing
public import Aeneas.Concurrent.RoundTrip
@[expose] public section
open Aeneas.Std Aeneas.Std.WP
namespace Aeneas.Concurrent.Replica.Stream
open extracted_replica Driver
abbrev Bytes := Slice U8
abbrev Buffer := alloc.vec.Vec U8

theorem equal (x y : Bytes) : framing.associated x y ⦃ b => b ↔ x.val = y.val ⦄ := by
  apply spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y ?_)
  · intro b hb
    rw [hb]
    simp [Slice.eq_iff]
  · intro a b
    simp

theorem size (x : Bytes) (n : U32) :
    framing.payload x n = .ok true ↔ x.val.length = n.val := by
  simp [framing.payload,lift]
  have eq (a b : Usize) : a = b ↔ a.val = b.val :=
    ⟨fun e => congrArg UScalar.val e,fun e => UScalar.eq_of_val_eq e⟩
  rw [eq]
  simp

theorem appended (v : Buffer) (part : Bytes) (bound : v.val.length + part.val.length ≤ Usize.max) :
    framing.append v part ⦃ out => out.val = v.val ++ part.val ⦄ := by
  unfold framing.append alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left bound]
  apply spec_bind (List.clone_spec (clone := core.clone.CloneU8.clone) (l := part.val) (by intros; rfl))
  intro x hx
  simp [hx.1]


theorem encode_request (h i n b : Bytes)
    (fits : h.val.length+i.val.length+n.val.length+b.val.length ≤ Usize.max) :
    framing.encode_request h i n b ⦃ out => out.val = h.val ++ i.val ++ n.val ++ b.val ⦄ := by
  unfold framing.encode_request
  apply spec_bind (appended _ _ (by simp))
  intro x hx
  apply spec_bind (appended _ _ (by simp [hx]; grind))
  intro y hy
  apply spec_bind (appended _ _ (by simp [hy,hx]; grind))
  intro z hz
  apply spec_mono (appended _ _ (by simp [hz,hy,hx]; grind))
  intro v hv
  rw [hv,hz,hy,hx]
  simp

theorem encode_reply (req h b : Bytes)
    (fits : req.val.length+h.val.length+b.val.length ≤ Usize.max) :
    framing.encode_reply req h b ⦃ out => out.val = req.val ++ h.val ++ b.val ⦄ := by
  unfold framing.encode_reply
  apply spec_bind (appended _ _ (by simp))
  intro x hx
  apply spec_bind (appended _ _ (by simp [hx]; grind))
  intro y hy
  apply spec_mono (appended _ _ (by simp [hy,hx]; grind))
  intro v hv
  rw [hv,hy,hx]
  simp

theorem cut (x : Bytes) (n : Usize) (h : n.val ≤ x.val.length) :
    ∃ a b : Bytes, framing.cut x n = .ok (some (a,b)) ∧
      a.val = x.val.take n.val ∧ b.val = x.val.drop n.val := by
  simp [framing.cut,core.slice.Slice.split_at,h,not_lt.mpr h,List.splitAt_eq]

theorem feeding (x : Buffer) (y : Bytes) (limit : Usize) (bound : x.val.length + y.val.length ≤ limit.val) :
    framing.feed x y limit ⦃ ok out => ok ∧ out.val = x.val ++ y.val ⦄ := by
  have low : (alloc.vec.Vec.len x).val ≤ limit.val := by simp; grind
  unfold framing.feed
  dsimp only
  rw [ite_eq_right (show ¬alloc.vec.Vec.len x > limit from not_lt.mpr low)]
  apply spec_bind (UScalar.sub_spec low)
  intro left sub
  simp only [gt_iff_lt]
  split
  · simp at *
    grind
  · apply spec_bind (appended _ _ (le_trans bound (by have := limit.hBounds; simp [Usize.max,Usize.numBits] at *; grind)))
    intro out eq
    simp [eq]

theorem overflow (x : Buffer) (y : Bytes) (limit : Usize)
    (tooMuch : limit.val < x.val.length + y.val.length) :
    framing.feed x y limit ⦃ ok out => ok = false ∧ out = x ⦄ := by
  unfold framing.feed
  dsimp only
  split
  · simp
  · rename_i le
    apply spec_bind (UScalar.sub_spec (le_of_not_gt le))
    intro left sub
    split
    · simp
    · simp at *
      grind

def turn (input fits : Bool) :=
  path (fun op => if op == .read_chunk then input else fits) drain_stream

theorem loop_path (input fits : Bool) :
    turn input fits = (if input then [.read_chunk,.add_chunk] else [.read_chunk],
      if input && fits then .back else .done) := by
  cases input <;> cases fits <;> rfl

def finished (eof : Bool) := path (fun _ => eof) read_frame

theorem release (eof : Bool) :
    finished eof = (if eof then [.drain_stream,.at_eof,.release_frame]
      else [.drain_stream,.at_eof],.done) := by cases eof <;> rfl

def collect (limit : Usize) (eof : Bool) : Buffer → List Bytes → Result (Option Buffer)
  | x, [] => .ok (if Effect.release_frame ∈ (finished eof).1 then some x else none)
  | x, c :: rest => do
    let (ok,out) ← framing.feed x c limit
    if (turn true ok).2 == .back then collect limit eof out rest else .ok none

def flatten (chunks : List Bytes) := chunks.flatMap Slice.val

theorem assembled (limit : Usize) (eof : Bool) (chunks : List Bytes) (x : Buffer)
    (fits : x.val.length ≤ limit.val) :
    collect limit eof x chunks ⦃ r => r.map (fun v => v.val) =
      (if eof ∧ x.val.length + (flatten chunks).length ≤ limit.val then
        some (x.val ++ flatten chunks) else none) ⦄ := by
  induction chunks generalizing x with
  | nil => cases eof <;> simp [collect,release,flatten,fits]
  | cons c rest ih =>
    rw [collect]
    by_cases bound : x.val.length + c.val.length ≤ limit.val
    · apply spec_bind (feeding _ _ _ bound)
      rintro ⟨ok,out⟩ ⟨rfl,ho⟩
      have step := ih out (by simpa [ho] using bound)
      simpa [loop_path,ho,flatten,List.flatMap_cons,Nat.add_assoc] using step
    · apply spec_bind (overflow _ _ _ (lt_of_not_ge bound))
      rintro ⟨ok,out⟩ ⟨rfl,_⟩
      simp [loop_path,flatten]
      grind

theorem client_width (x : Bytes) :
    framing.client x = .ok true ↔ x.val.length = 9 := by
  simp [framing.client]
  constructor
  · intro e
    simpa using congrArg UScalar.val e
  · intro e
    apply UScalar.eq_of_val_eq
    simpa using e

theorem short (x : Bytes) (n : Usize) (h : ¬ n.val ≤ x.val.length) :
    framing.cut x n = .ok none := by
  simp [framing.cut,lt_of_not_ge h]

theorem split_at (x : Bytes) (n : Usize) (a b : List U8)
    (both : x.val = a ++ b) (width : a.length = n.val) :
    ∃ l r : Bytes, framing.cut x n = .ok (some (l,r)) ∧ l.val = a ∧ r.val = b := by
  obtain ⟨l,r,e,p,q⟩ := cut x n (by simp [both,width])
  exact ⟨l,r,e,by rw [p,both,← width,List.take_left],by rw [q,both,← width,List.drop_left]⟩

theorem request_complete (x id : Bytes) (head len body : List U8)
    (bytes : x.val = head ++ id.val ++ len ++ body) (hh : head.length = 9) (hl : len.length = 4) :
    framing.request x id ⦃ r => r.map (fun v => (v.1.val,v.2.1.val,v.2.2.val)) =
      some (head,len,body) ⦄ := by
  obtain ⟨h,t,e,a,b⟩ := split_at x 9#usize head (id.val ++ (len ++ body))
    (by simp [bytes]) (by simpa using hh)
  obtain ⟨g,u,f,c,d⟩ := split_at t (Slice.len id) id.val (len ++ body) b (by simp)
  obtain ⟨l,v,k,i,j⟩ := split_at u 4#usize len body d (by simpa using hl)
  simp [framing.request,e,f]
  apply spec_bind (equal g id)
  intro ok valid
  have yes := valid.mpr c
  simp [yes,k,a,i,j]

theorem reply_complete (x sent : Bytes) (head body : List U8)
    (bytes : x.val = sent.val ++ head ++ body) (hh : head.length = 21) :
    framing.reply x sent ⦃ r => r.map (fun v => (v.1.val,v.2.val)) = some (head,body) ⦄ := by
  obtain ⟨g,t,e,a,b⟩ := split_at x (Slice.len sent) sent.val (head ++ body)
    (by simp [bytes]) (by simp)
  obtain ⟨h,l,f,c,d⟩ := split_at t 21#usize head body b (by simpa using hh)
  simp [framing.reply,e]
  apply spec_bind (equal g sent)
  intro ok valid
  have yes := valid.mpr a
  simp [yes,f,c,d]

theorem pieces (x : Bytes) (n : Usize) (bound : n.val ≤ x.val.length) :
    ∃ a b : Bytes, framing.cut x n = .ok (some (a,b)) ∧
      x.val = a.val ++ b.val ∧ a.val.length = n.val := by
  obtain ⟨a,b,eq,ha,hb⟩ := cut x n bound
  exact ⟨a,b,eq,by rw [ha,hb,List.take_append_drop],by simp [ha,bound]⟩

theorem request_sound (x id : Bytes) :
    framing.request x id ⦃ r => ∀ h n body, r = some (h,n,body) →
      h.val.length = 9 ∧ n.val.length = 4 ∧ x.val = h.val ++ id.val ++ n.val ++ body.val ⦄ := by
  unfold framing.request
  by_cases first : (9#usize).val ≤ x.val.length
  · obtain ⟨h,t,e,p,wh⟩ := pieces x _ first
    by_cases second : (Slice.len id).val ≤ t.val.length
    · obtain ⟨g,u,f,q,_⟩ := pieces t _ second
      simp [e,f]
      apply spec_bind (equal g id)
      intro ok valid
      cases ok
      · simp
      · have same := valid.mp rfl
        by_cases third : (4#usize).val ≤ u.val.length
        · obtain ⟨l,v,k,z,wl⟩ := pieces u _ third
          simp [k,p,q,same,z,wh,wl]
        · simp [short u _ third]
    · simp [e,short t _ second]
  · simp [short x _ first]

theorem reply_sound (x sent : Bytes) :
    framing.reply x sent ⦃ r => ∀ h body, r = some (h,body) →
      h.val.length = 21 ∧ x.val = sent.val ++ h.val ++ body.val ⦄ := by
  unfold framing.reply
  by_cases first : (Slice.len sent).val ≤ x.val.length
  · obtain ⟨a,t,e,p,_⟩ := pieces x _ first
    simp only [e,bind_ok]
    apply spec_bind (equal a sent)
    intro ok valid
    cases ok
    · simp
    · have same := valid.mp rfl
      by_cases second : (21#usize).val ≤ t.val.length
      · obtain ⟨h,v,f,q,w⟩ := pieces t _ second
        simp [f,p,q,same,w]
      · simp [short t _ second]
  · simp [short x _ first]

end Aeneas.Concurrent.Replica.Stream
