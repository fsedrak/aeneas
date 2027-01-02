module
public import Aeneas.Concurrent.RetryProof
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Durable
namespace Aeneas.Concurrent.Replica.Client.Retry

/-- Project a command onto the retrying API. Internal worker steps retain
their own IDs in the sequential witness. -/
def submission (q : Request) : Option U32 :=
  match q.cmd with
  | some (.submit v) => some v
  | _ => none

def visible (q : Request) (r : Row) := view q.key (submission q) r

def keep (h : History) (b : U64) := (h.request b).cmd.isSome || h.completed.contains b

/-- The caller supplies logical IDs, never derived from job keys. An
unanswered read has no effect. A lease, result or answered read has a
single selected occurrence. A logical write may have many ballot tags. -/
structure Group (h l : History) where
  tag : U64 → U64
  request : ∀ b, l.request (tag b) = h.request b
  invoked : ∀ b, h.invoked b → l.invoked (tag b)
  start : ∀ b, l.start (tag b) ≤ h.start b
  unique : ∀ x y, keep h x → keep h y → tag x = tag y →
    submission (h.request y) = none → x = y
  results : l.completed = h.completed.map tag
  distinct : l.completed.Nodup
  record : ∀ b ∈ h.completed, h.finish b ≤ l.finish (tag b) ∧
    visible (l.request (tag b)) (l.answer (tag b)) = visible (h.request b) (h.answer b)

variable {h l : History} (g : Group h l)

theorem Group.completed (i : U64) (mi : i ∈ l.completed) :
    ∃ b ∈ h.completed, g.tag b = i ∧ h.finish b ≤ l.finish i ∧
      visible (l.request i) (l.answer i) = visible (h.request b) (h.answer b) := by
  rw [g.results] at mi
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mi
  exact ⟨b,mb,rfl,g.record b mb⟩

def add (ids : List U64) (b : U64) :=
  if keep h b ∧ g.tag b ∉ ids then ids ++ [g.tag b] else ids

def compact (xs : List U64) := xs.foldl (add g) []

theorem snoc (xs : List U64) (x : U64) :
    compact g (xs ++ [x]) = add g (compact g xs) x := by simp [compact]

theorem retained_id (xs : List U64) (i : U64) :
    i ∈ compact g xs ↔ ∃ x ∈ xs, keep h x ∧ g.tag x = i := by
  induction xs using List.reverseRecOn with
  | nil => simp [compact]
  | append_singleton xs x ih =>
    rw [snoc,add]
    split <;> simp [ih] <;> grind

theorem extends_order (xs ys : List U64) : compact g xs <+: compact g (xs ++ ys) := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc,snoc,add]
    split
    · exact ih.trans (List.prefix_append ..)
    · exact ih

def disk (h : History) (xs : List U64) :=
  (erase h.request xs).foldl applySpec ({} : World).disk

theorem disk_append (h : History) (xs ys : List U64) :
    disk h (xs ++ ys) = (erase h.request ys).foldl applySpec (disk h xs) := by
  simp [disk,erase,List.filterMap_append]

theorem fixed_value (xs : List Entry) (d : Disk) (i : U32) (p : (d i).present) :
    (xs.foldl applySpec d i).present ∧ (xs.foldl applySpec d i).value = (d i).value := by
  induction xs generalizing d with
  | nil => exact ⟨p,rfl⟩
  | cons e xs ih =>
    have one : (applySpec d e i).present ∧ (applySpec d e i).value = (d i).value := by
      unfold applySpec write
      split
      · rename_i same
        subst i
        have change := spec_change (d e.1) e.2
        generalize d e.1 = old at change p ⊢
        generalize (spec old e.2).1 = new at change ⊢
        cases change <;> grind
      · exact ⟨p,rfl⟩
    obtain ⟨pr,v⟩ := ih _ one.1
    exact ⟨pr,v.trans one.2⟩

theorem posted (h : History) (xs : List U64) (b : U64) (v : U32)
    (cmd : (h.request b).cmd = some (.submit v)) :
    (disk h (xs ++ [b]) (h.request b).key).present := by
  rw [disk_append]
  simp [erase,cmd,applySpec,write,spec]
  split <;> simp_all


theorem already (h : History) {xs : List U64} {b : U64} (mem : b ∈ xs)
    {v : U32} (cmd : (h.request b).cmd = some (.submit v)) :
    (disk h xs (h.request b).key).present := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  rw [← List.singleton_append,← List.append_assoc,disk_append]
  exact (fixed_value _ _ _ (posted h pre b v cmd)).1

theorem duplicate {xs : List U64} {x : U64} (new : x ∉ xs) (k : keep h x)
    (old : g.tag x ∈ compact g xs) : ∃ v, (h.request x).cmd = some (.submit v) := by
  obtain ⟨b,mem,kb,e⟩ := (retained_id g ..).mp old
  have ne : submission (h.request x) ≠ none := by
    intro absent
    exact new ((g.unique _ _ kb k e absent) ▸ mem)
  unfold submission at ne
  split at ne <;> grind

theorem replay (xs : List U64) (nd : xs.Nodup) :
    disk l (compact g xs) = disk h xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    obtain ⟨distinct,_,sep⟩ := List.nodup_append.mp nd
    have new : x ∉ xs := fun m => sep x m x (by simp) rfl
    have prev := ih distinct
    rw [snoc,add,disk_append]
    split
    · rw [disk_append,prev]
      cases cmd : (h.request x).cmd <;> simp [erase,g.request,cmd]
    · rename_i skip
      by_cases k : keep h x
      · have mem : g.tag x ∈ compact g xs := by grind
        obtain ⟨v,cmd⟩ := duplicate g new k mem
        have present := already l mem (by rw [g.request,cmd] : (l.request (g.tag x)).cmd = some (.submit v))
        rw [g.request,prev] at present
        rw [prev]
        simp [erase,cmd,applySpec,spec,present]
        funext i
        unfold write
        split <;> grind
      · have absent : (h.request x).cmd = none := by simpa [keep] using (show ¬(h.request x).cmd.isSome from fun y => k (by simp [keep,y]))
        simp [prev,erase,absent]

theorem answer_prefix {xs : List U64} {x : U64} (new : x ∉ xs) (k : keep h x) :
    ∃ pre post, compact g (xs ++ [x]) = pre ++ [g.tag x] ++ post ∧
      visible (h.request x) (disk l (compact g (xs ++ [x])) (h.request x).key) =
      visible (l.request (g.tag x)) (sequential l (pre ++ [g.tag x]) (g.tag x)) := by
  rw [snoc,add]
  split
  · refine ⟨compact g xs,[],by simp,?_⟩
    unfold sequential
    rw [g.request]
    rfl
  · rename_i skip
    have mem : g.tag x ∈ compact g xs := by grind
    obtain ⟨v,cmd⟩ := duplicate g new k mem
    obtain ⟨pre,post,eq⟩ := List.append_of_mem mem
    rw [← List.singleton_append,← List.append_assoc] at eq
    refine ⟨pre,post,eq,?_⟩
    have pr := posted l pre (g.tag x) v (by rw [g.request,cmd])
    rw [g.request] at pr
    obtain ⟨p,e⟩ := fixed_value (erase l.request post) _ _ pr
    change _ = visible _ (disk l _ _)
    rw [eq,disk_append,g.request]
    simp [visible,view,submission,cmd,p,e,pr]

def Timely (h : History) (xs : List U64) :=
  xs.Pairwise (fun x y => y ∈ h.completed → ¬h.finish y < h.start x)

theorem logical_order (xs : List U64) (order : Timely h xs)
    (allDone : ∀ b ∈ h.completed, b ∈ xs) (ys : List U64) (sub : ys <+: xs) :
    (compact g ys).Nodup ∧ Timely l (compact g ys) := by
  induction ys using List.reverseRecOn with
  | nil => simp [compact,Timely]
  | append_singleton ys y ih =>
    have shorter := (List.prefix_append ys [y]).trans sub
    obtain ⟨nd,prev⟩ := ih shorter
    rw [snoc,add]
    split
    · rename_i addY
      constructor
      · rw [List.nodup_append]
        refine ⟨nd,by simp,?_⟩
        intro i mi j mj e
        obtain rfl := List.mem_singleton.mp mj
        exact addY.2 (e ▸ mi)
      · apply List.pairwise_append.mpr
        refine ⟨prev,by simp,?_⟩
        intro i mi j mj done reverse
        obtain rfl := List.mem_singleton.mp mj
        obtain ⟨x,mx,_,rfl⟩ := (retained_id g ..).mp mi
        obtain ⟨b,mb,e,late,_⟩ := g.completed _ done
        have outside : b ∉ ys := fun m => addY.2
          ((retained_id g ..).mpr ⟨b,m,by simp [keep,mb],e⟩)
        obtain ⟨tail,rfl⟩ := shorter
        have after := (List.mem_append.mp (allDone _ mb)).resolve_left outside
        exact (List.pairwise_append.mp order).2.2 x mx b after mb
          (lt_of_le_of_lt late (lt_of_lt_of_le reverse (g.start x)))
    · exact ⟨nd,prev⟩

/-- Unique logical operations in real-time order, with the response
projection of the retry API at each operation's sequential prefix. -/
def Atomic (l : History) :=
  ∃ ys : List U64, ys.Nodup ∧ (∀ i ∈ ys, l.invoked i) ∧ Timely l ys ∧
    ∀ i ∈ l.completed, ∃ pre post, ys = pre ++ [i] ++ post ∧
      visible (l.request i) (l.answer i) =
        visible (l.request i) (sequential l (pre ++ [i]) i)

include g in
theorem logical (physical : Linearizable h) : Atomic l := by
  obtain ⟨xs,nd,called,order,answers⟩ := physical
  have allDone (x) (m : x ∈ h.completed) : x ∈ xs := by
    obtain ⟨pre,post,e,_⟩ := answers x m
    simp [e]
  obtain ⟨distinct,timely⟩ := logical_order g xs order allDone xs (List.prefix_refl _)
  refine ⟨compact g xs,distinct,?_,timely,?_⟩
  · intro i mi
    obtain ⟨x,hx,_,rfl⟩ := (retained_id g ..).mp mi
    exact g.invoked x (called x hx)
  · intro i mi
    obtain ⟨x,mx,rfl,_,v⟩ := g.completed _ mi
    obtain ⟨pre,post,eq,obs⟩ := answers x mx
    rw [eq] at nd ⊢
    have n := (List.nodup_append.mp nd).1
    have fresh : x ∉ pre := fun m => (List.nodup_append.mp n).2.2 x m x (by simp) rfl
    obtain ⟨a,b,split,output⟩ := answer_prefix g fresh (by simp [keep,mx])
    obtain ⟨tail,t⟩ := extends_order g (pre ++ [x]) post
    refine ⟨a,b ++ tail,by rw [← t,split,List.append_assoc],?_⟩
    rw [v,obs,← output,replay g _ n]
    rfl

open Aeneas.Std.WP Transport Adapter
open scoped Classical

/-- Only durable state is retained here. A crash that leaves a new image
is represented by a voter step followed by loss of the response. -/
inductive Fault where
  | loss | timeout | crash (i : Node) | restart (i : Node) | duplicate | idle

def Promises (h : History) (st : Nat → Ledger) (limit : Nat) (b : U64) :=
  impl.majority (fun i => ∃ t, h.start b ≤ t ∧ t < limit ∧
    impl.allow true b ((st t).high i) ((st t).last i) ∧ st (t+1) = promise (st t) i b)

inductive Tick (h : History) (st : Nat → Ledger) (n : Nat) : Ledger → Prop where
  | interrupt (reason : Fault) : Tick h st n (st n)
  | prepare {i b} (allowed : impl.allow true b ((st n).high i) ((st n).last i)) :
      Tick h st n (promise (st n) i b)
  | issue {b k} (call : h.invoked b) (receipts : Promises h st n b)
      (allowed : impl.allow false b ((st n).high (owner b)) ((st n).last (owner b)))
      (cert : Election impl (st n) b k) : Tick h st n (propose (st n) b k [b])
  | vote {i b} (allowed : impl.allow false b ((st n).high i) ((st n).last i))
      (sent : issued (st n) b) : Tick h st n (recordVote (st n) i b (st n).logs)

theorem tick_step {st : Nat → Ledger} {n : Nat} {u : Ledger} (e : Tick h st n u) :
    Step impl (st n) u := by
  cases e with
  | interrupt _ => exact .idle
  | prepare a => exact .prepare a
  | issue _ _ a c => exact .issue a c
  | vote a v => exact .accept a v

/-- The remote RPC witness supplies the row via the extracted log replay.
Only successfully received responses appear in the completed list. -/
def ReceiptIO (h : History) (st : Nat → Ledger) (b : U64) :=
  ∃ (F W R : Type) (file : FileRun F) (bytes : Stream.Bytes) (tx rx : Link W R), ∃ (id body : Stream.Bytes), ∃ m old d diskId,
    snapshot diskId b b body.val = .ok bytes.val ∧ persist file bytes = .ok true ∧
    IOAccepted file bytes tx rx id body b m old ((diskView h.request (st (h.finish b))).logs b) d ∧
    h.answer b = d (h.request b).key

theorem readback {st : Nat → Ledger} {b : U64} (cert : ReceiptIO h st b) :
    h.answer b = recover ((diskView h.request (st (h.finish b))).logs b) (h.request b).key := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,_,_,_,ok,answer⟩ := cert
  obtain ⟨_,_,_,_,_,_,_,_,resp⟩ := spec_exists ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,xs,eq,rd⟩ := spec_exists resp
  rw [log_eq] at eq
  rw [Result.ok.injEq] at eq
  rw [answer,eq,rd]

structure Execution (h : History) (st : Nat → Ledger) (last : Nat) where
  initial : st 0 = {}
  events : ∀ n, n < last → Tick h st n (st (n+1))
  distinct : h.completed.Nodup
  acks : U64 → List Node
  votes : ∀ b i, i ∈ acks b → ∃ n, n ≤ h.finish b ∧ (st n).voted i b
  finished : ∀ b ∈ h.completed, h.finish b ≤ last
  gate : ∀ b ∈ h.completed, ∃ leader : Bool,
    let ok := decide (impl.majority (fun i => i ∈ acks b))
    Effect.answer_client ∈ (Driver.client leader (h.request b).cmd.isSome ok ok).1
  observed : ∀ b ∈ h.completed, ReceiptIO h st b

variable {st : Nat → Ledger} {last : Nat} (e : Execution h st last)

include e in
theorem tagged (called : U64 → Prop)
    (attach : ∀ n, n < last → ∀ b, h.invoked b → Promises h st n b → called b)
    (t : Nat) (le : t ≤ last) : Run called (st t) := by
  induction t with
  | zero => rw [e.initial]; exact .init
  | succ n ih =>
    have p := ih (by grind)
    generalize eq : st (n+1) = u
    have tick := e.events n le
    rw [eq] at tick
    cases tick with
    | interrupt _ => exact p
    | prepare a => exact .prepare p a
    | issue c r a q => exact .send p (attach n le _ c r) a q
    | vote a v => exact .accept p a v

noncomputable def schedule (e : Execution h st last) : Schedule h st last := by
  classical
  refine ⟨e.initial,fun n lt => tick_step (e.events n lt),
    tagged e _ (fun _ _ _ c _ => c) _ le_rfl,e.distinct,?_,
    fun b => if b ∈ h.completed then e.acks b else [],?_,e.finished,?_,
    fun b m => readback (e.observed b m)⟩
  · rintro b ⟨c,sent,mem⟩
    have tags := tagged e (Promises h st last) (by
      intro n lt a _ prior
      unfold Promises at *
      rw [correspondence] at prior ⊢
      simp only [model] at prior ⊢
      apply mono prior
      rintro i ⟨t,lo,hi,rest⟩
      exact ⟨t,lo,lt_trans hi lt,rest⟩) last le_rfl
    exact ((good tags).2 _ sent).2.2 b mem |>.1
  · intro b i m
    simp at m
    obtain ⟨n,lo,v⟩ := e.votes b i m.2
    have hi := e.finished b m.1
    generalize eq : h.finish b = time at *
    clear eq
    induction time,lo using Nat.le_induction with
    | base => exact v
    | succ j _ ih =>
      have previous := ih (by grind)
      have step := tick_step (e.events j hi)
      generalize u : st (j+1) = result at *
      cases step with
      | idle | prepare _ => exact previous
      | issue _ _ | accept _ _ => exact Or.inl previous
  · intro b m
    simpa only [ite_eq_left m] using e.gate b m

include e in
theorem chosen_at_end {b : U64} (m : b ∈ h.completed) :
    chosen model (st last) b ∧ (st last).logs b = (st (h.finish b)).logs b := by
  have sc := schedule e
  obtain ⟨_,gate⟩ := sc.gate b m
  dsimp only at gate
  have ok := (Driver.reply_gate _ _ _ _).mp gate
  simp only [ite_self] at ok
  have majority := of_decide_eq_true ok.2
  exact keep_result sc (acknowledged _ (sc.durable _) majority) (sc.finished b m) le_rfl

include e in
theorem model_answer {b : U64} (m : b ∈ h.completed) :
    let s := diskView h.request (st last)
    Reach model s ∧ chosen model s b ∧ Corresponds (disk h ((st last).logs b)) ∧
      h.answer b = disk h ((st last).logs b) (h.request b).key := by
  obtain ⟨chosenAt,eq⟩ := chosen_at_end e m
  have r := erasure h.request (schedule e).tags
  have c : chosen impl (diskView h.request (st last)) b := by
    rw [correspondence]
    exact chosenAt
  obtain ⟨a,b',d,corr⟩ := (verified _ _ _).mp ⟨r,c,rfl⟩
  have result := (schedule e).readback b m
  dsimp only [diskView] at d result corr ⊢
  rw [← eq] at result
  rw [← d] at corr result
  exact ⟨a,b',corr,result⟩

include e g in
theorem safety : Atomic l ∧ Linearizable h ∧ ∀ b ∈ h.completed,
    Corresponds (disk h ((st last).logs b)) ∧
    h.answer b = disk h ((st last).logs b) (h.request b).key := by
  have lin := client_linearizability (schedule e)
  exact ⟨logical g lin,lin,fun _ m => (model_answer e m).2.2⟩

/-- Link the first delivered response to its timestamped ballot and
logical caller. Later entries of the stream are only possible retries. -/
structure Recorded {T : Type} {net : retry.Exchange T} {key : U32} {cmd : Option U32}
    (s : Script net key cmd) (h : History) (op : U64) (g : Group h l) : Prop where
  match_call : ∀ k, ready (s.trial k) k cmd → (∀ j, j < k → ¬ready (s.trial j) j cmd) →
    ∃ b ∈ h.completed, g.tag b = op ∧
      (h.request b).key = key ∧ submission (h.request b) = cmd ∧
      (s.trial k).row = h.answer b

include e in
theorem client_end_to_end {T : Type} {net : retry.Exchange T} {key : U32} {cmd : Option U32}
    (s : Script net key cmd) (op : U64) (recorded : Recorded s h op g)
    {polls : Nat → Driver.Sample} {start timeout live}
    (elect : Driver.Stable polls start timeout live)
    (window : ∀ n, start ≤ n → (polls n).leader → ∃ leader, Window s.trial n leader) :
    Atomic l ∧ op ∈ l.completed ∧ ∃ n k b, start ≤ n ∧ (polls n).leader ∧ k ≤ n+2 ∧
      b ∈ h.completed ∧ g.tag b = op ∧ Corresponds (disk h ((st last).logs b)) ∧
      retry.run net (s.state 0) key cmd =
        .ok (visible (l.request op) (l.answer op),s.state (k+1)) ∧
      visible (l.request op) (l.answer op) =
        view key cmd (disk h ((st last).logs b) key) := by
  obtain ⟨n,k,lo,won,hi,hit,early,result⟩ := progress s elect window
  obtain ⟨b,m,same,keyEq,cmdEq,value⟩ := recorded.match_call k hit early
  have done : op ∈ l.completed := by rw [g.results]; exact List.mem_map.mpr ⟨b,m,same⟩
  have output := (g.record b m).2
  rw [same] at output
  obtain ⟨atomic,_,rows⟩ := safety g e
  obtain ⟨corr,read⟩ := rows b m
  refine ⟨atomic,done,n,k,b,lo,won,hi,m,same,corr,?_,?_⟩
  · rw [result,value,output]
    simp [visible,keyEq,cmdEq]
  · rw [output,read]
    simp [visible,keyEq,cmdEq]

end Aeneas.Concurrent.Replica.Client.Retry
