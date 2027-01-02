module
public import Aeneas.Concurrent.DurableChannel
@[expose] public section
open Aeneas.Std Aeneas.Concurrent Aeneas.Concurrent.Durable
namespace extracted_durable

theorem correspondence (s : World) (schedule : List Action) :
    deployed s schedule = replay model s schedule := by
  unfold deployed
  rw [worker_eq,handler_eq]
  rfl

theorem verified (schedule : List Action) (result : World) :
    deployed {} schedule = result ↔
      replay model {} schedule = result ∧ ∃ q, Tracks result.disk q := by
  rw [correspondence]
  constructor
  · rintro rfl
    exact ⟨rfl,channel schedule⟩
  · exact And.left

theorem committed_once (s : World) (id : U32) (schedule : List Action)
    (present : (s.disk id).present = true) (done : (s.disk id).done = true) :
    (deployed s schedule).disk id = s.disk id := by
  rw [correspondence]
  induction schedule generalizing s with
  | nil => rfl
  | cons a tail ih =>
    have h := per_key s a id
    have eq : (step model s a).disk id = s.disk id := by
      generalize s.disk id = before at h present done ⊢
      generalize (step model s a).disk id = after at h ⊢
      cases h <;> grind
    exact (ih _ (by rw [eq,present]) (by rw [eq,done])).trans eq

theorem fencing (s : World) (id : U32) (schedule : List Action)
    (present : (s.disk id).present = true) :
    let final := (deployed s schedule).disk id
    final.present = true ∧ final.value = (s.disk id).value ∧
    (s.disk id).generation ≤ final.generation := by
  rw [correspondence]
  induction schedule generalizing s with
  | nil => exact ⟨present,rfl,le_refl _⟩
  | cons a tail ih =>
    have h := per_key s a id
    have one : ((step model s a).disk id).present = true ∧
        ((step model s a).disk id).value = (s.disk id).value ∧
        (s.disk id).generation ≤ ((step model s a).disk id).generation := by
      generalize s.disk id = before at h present ⊢
      generalize (step model s a).disk id = after at h ⊢
      cases h <;> simp_all
      grind
    obtain ⟨p,v,g⟩ := ih _ one.1
    exact ⟨p,v.trans one.2.1,le_trans one.2.2 g⟩

theorem reject_reply (r : Row) (v token : U32) (now : U64) (cut : Cut)
    (bad : token < r.generation ∨ token ≠ r.generation ∨ r.expiry ≤ now ∨
      v ≠ r.value ∨ r.done = true ∨ token = 0#u32) :
    extracted r (.reply v token now) cut = some (r,none) := by
  have invalid : ¬ current r v token now := by
    simp [current] at *
    grind
  rw [handler_eq]
  cases cut <;> simp [model,spec,invalid,atomic]

theorem restart (s : World) :
    deployed s [.power false,.power true] = {s with online := true} := by rfl

theorem commit_before_send (s : World) (id : U32) (t : U32) (n d : U64)
    (up : s.online = true) (ok : grant (s.disk id) t n d) :
    let next := step extracted s (.input id (.lease t n d) .after)
    next.online = false ∧ next.requests = s.requests ∧
      next.disk id = {s.disk id with generation := t,expiry := d} := by
  simp [handler_eq,step,stepWith,consume,model,spec,ok,atomic,update,write,up]

/-- Recovery witness. After connectivity returns, one fresh lease, one
    delivered request and its timely response suffice for completion.
    Arbitrarily many old datagrams may still be in either bag. -/
theorem recover (s : World) (id t : U32) (n d received : U64)
    (ok : grant (s.disk id) t n d) (timely : received < d) :
    let p : Packet := ⟨id,(s.disk id).value,t⟩
    let final := deployed s [.power true,.link true,.input id (.lease t n d) .normal,
      .work p,.input id (.reply p.value t received) .normal]
    final.disk id = {s.disk id with generation := t,expiry := d,done := true} := by
  have nonzero : t ≠ 0#u32 := by
    have higher := ok.2.2.2.2
    simp at higher ⊢
    grind
  have valid : current {s.disk id with generation := t,expiry := d} (s.disk id).value t received :=
    ⟨ok.1,ok.2.1,nonzero,rfl,rfl,timely⟩
  simp [correspondence,replay,step,stepWith,consume,model,spec,atomic,update,write,ok,valid]

end extracted_durable
