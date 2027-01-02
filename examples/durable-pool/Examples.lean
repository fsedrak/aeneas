import Aeneas.Concurrent.DurableEndToEnd
open Aeneas.Std Aeneas.Concurrent.Durable extracted_durable

def id7 : U32 := 7#u32
def old : Packet := ⟨id7,42#u32,1#u32⟩
def fresh : Packet := ⟨id7,42#u32,2#u32⟩
def submit : Action := .input id7 (.submit 42#u32) .normal
def assign : Action := .input id7 (.lease 1#u32 0#u64 10#u64) .normal
def renew : Action := .input id7 (.lease 2#u32 10#u64 20#u64) .normal
def stale : Action := .input id7 (.reply 42#u32 1#u32 11#u64) .normal
def commit : Action := .input id7 (.reply 42#u32 2#u32 14#u64) .normal

-- Retain an old response across the outage and deliver it after re-leasing.
def delayed := [submit,assign,.duplicate false old,.work old,.lose false old,
                .link false,.power false,.power true,renew,.link true,stale]

example : ((deployed {} delayed).disk id7).done = false := by
  rw [correspondence]; rfl

example : (deployed {} (delayed ++ [.work fresh,.duplicate true fresh,commit,commit,
    .power false,.power true,.input id7 (.submit 99#u32) .normal])).disk id7 =
    ⟨true,42#u32,2#u32,20#u64,true⟩ := by
  rw [correspondence]; rfl

example : ((deployed {} [submit,assign,.link false,.work old]).replies) = [] := by
  rw [correspondence]; rfl

example : ((deployed {} [submit,assign,.work old,
    .input id7 (.reply 42#u32 1#u32 10#u64) .normal]).disk id7).done = false := by
  rw [correspondence]; rfl

example : (deployed {} [submit,.input id7 (.lease 1#u32 0#u64 10#u64) .before,
    .power true]).disk id7 = {present := true,value := 42#u32} := by
  rw [correspondence]; rfl

-- An incorrect IR that sends before persistence leaks a packet on a failed write.
example : eval (fun _ : Nat => (2,true)) .before [.load,.apply,.guardSend,.transmit,.persist]
    {disk := 1} = some (1,some 2) := by rfl
example : eval (fun _ : Nat => (2,true)) .before program {disk := 1} =
    some (1,none) := by rfl

#print axioms extracted_durable.verified
#print axioms extracted_durable.correspondence
#print axioms extracted_durable.committed_once
#print axioms extracted_durable.fencing
#print axioms extracted_durable.reject_reply
#print axioms extracted_durable.restart
#print axioms extracted_durable.commit_before_send
#print axioms extracted_durable.recover
#print axioms Aeneas.Concurrent.Durable.handler_eq
#print axioms Aeneas.Concurrent.Durable.worker_eq
#print axioms Aeneas.Concurrent.Durable.channel
#print axioms Aeneas.Concurrent.Durable.ordered
