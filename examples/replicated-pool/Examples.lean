import Aeneas.Concurrent.ReplicaEndToEnd
open Aeneas.Std Aeneas.Concurrent.Replica

def first : State Entry := promise (promise {} .a 3#u64) .b 3#u64
def work : List Entry := [(7#u32,.submit 42#u32), (7#u32,.lease 1#u32 0#u64 10#u64)]
def localVote := propose first 3#u64 0#u64 work
def quorumVote := recordVote localVote .b 3#u64 localVote.logs
def second := promise (promise quorumVote .b 7#u64) .c 7#u64
def retry : List Entry := [(7#u32,.lease 2#u32 10#u64 20#u64),
  (7#u32,.reply 42#u32 1#u32 11#u64), (7#u32,.reply 42#u32 2#u32 12#u64)]
def successor := propose second 7#u64 3#u64 retry
def finalState := recordVote successor .c 7#u64 successor.logs

theorem firstElection : Election model first 3#u64 0#u64 := by
  have r (n : Node) (h : n = .a ∨ n = .b) : Receipt first n 3#u64 0#u64 := by
    rcases h with rfl | rfl <;> exact ⟨le_rfl,by decide,.inl rfl,by simp [first,promise]⟩
  have a := r .a (.inl rfl)
  have b := r .b (.inr rfl)
  exact ⟨⟨.a,a⟩,.inl ⟨⟨_,a,lt_irrefl _⟩,⟨_,b,lt_irrefl _⟩⟩⟩

theorem restartElection : Election model second 7#u64 3#u64 := by
  have b : Receipt second .b 7#u64 3#u64 := by
    refine ⟨le_rfl,by decide,.inr (Or.inr ⟨rfl,rfl⟩),?_⟩
    intro t _ v
    rcases v with (v | ⟨_,rfl⟩) | ⟨_,rfl⟩
    · exact False.elim v
    · exact le_rfl
    · exact le_rfl
  have c : Receipt second .c 7#u64 0#u64 := by
    refine ⟨le_rfl,by decide,.inl rfl,?_⟩
    simp [second,promise,quorumVote,recordVote,localVote,propose,first,show owner 3#u64 = .a by rfl]
  exact ⟨⟨.b,b⟩,.inr (.inl ⟨⟨_,b,lt_irrefl _⟩,⟨_,c,by change ¬3#u64 < 0#u64; decide⟩⟩)⟩

example : Reach impl finalState := by
  rw [correspondence]
  have p : Reach model first := .next (.next .init (.prepare (by unfold model; dsimp; decide)))
    (.prepare (by unfold model; dsimp; decide))
  have q : Reach model localVote := .next p (.issue (by unfold model; dsimp; decide) firstElection)
  have r : Reach model quorumVote := .next q (.accept (by unfold model; dsimp; decide) (.inr ⟨rfl,rfl⟩))
  have t : Reach model second := .next (.next r (.prepare (by unfold model; dsimp; decide)))
    (.prepare (by unfold model; dsimp; decide))
  have u : Reach model successor := .next t (.issue (by unfold model; dsimp; decide) restartElection)
  exact .next u (.accept (by unfold model; dsimp; decide) (.inr ⟨rfl,rfl⟩))

example : ¬chosen impl localVote 3#u64 := by
  rw [correspondence]
  simp [chosen,model,majority,localVote,propose,recordVote,first,promise,show owner 3#u64 = .a by rfl]

example : chosen impl finalState 7#u64 := by
  rw [correspondence]
  exact .inr (.inl ⟨.inl (.inr ⟨rfl,rfl⟩),.inr ⟨rfl,rfl⟩⟩)

example : recover (finalState.logs 7#u64) 7#u32 = ⟨true,42#u32,2#u32,20#u64,true⟩ := by
  unfold recover
  rw [replay_eq]
  rfl

example : ¬impl.majority (fun i => i ∈ [Node.a,.a,.a]) := by
  rw [correspondence]
  simp [model,majority]

example : run false 7#u64 7#u64 3#u64 [.read,.decide,.reply,.sync] = .ok none := by
  simp [run,execute,advance_eq]

#print axioms ordered
#print axioms correspondence
#print axioms campaign
#print axioms acknowledged
#print axioms delayed
#print axioms retained
#print axioms fence
#print axioms prefix_commit
#print axioms verified
#print axioms failover

-- A real single-command campaign, including the local-first accept.
def candidate := propose first 3#u64 0#u64 [(7#u32,.submit 42#u32)]
def accepted := recordVote candidate .b 3#u64 candidate.logs

example : Trace {} accepted := by
  have p : Trace {} first := .next (.next .start
    (.promiseAck (by rw [correspondence]; unfold model; dsimp; decide)))
    (.promiseAck (by rw [correspondence]; unfold model; dsimp; decide))
  have v : Event first candidate := by
    have e := Event.leader (s := first) (b := 3#u64) (rest := [(.b,0#u64)])
      (some (7#u32,.submit 42#u32)) (.a,0#u64) rfl
      (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨le_rfl,by decide,.inl rfl,by simp [first,promise]⟩)
      (by
        rw [correspondence]
        exact .inl ⟨⟨0#u64,by simp⟩,⟨0#u64,by simp⟩⟩)
      (by rw [correspondence]; unfold model; dsimp; decide)
    simp only [correspondence,List.foldl_cons,List.foldl_nil,selectLog] at e
    split at e <;> exact e
  exact .next (.next p v) (.follower (.inr ⟨rfl,rfl⟩)
    (by rw [correspondence]; unfold model; dsimp; decide))

#print axioms publish
#print axioms across_restarts
