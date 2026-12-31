module
public import Aeneas.Concurrent.Orchestration
@[expose] public section
namespace Aeneas.Concurrent.PoolLayout
open Orchestration

inductive API where
  | offer | remove | shutdown | replace | send | take | finish | disconnect | deliver
  | mutex | arc | barrier | vec | rangeIter | next | clone | spawn | push | handles
  | map | collect | deref | lock | unwrapResult | mutable | join | unwrapJob | wait
  deriving DecidableEq

inductive Op where
  | ticket (reg value : Nat)
  | call (fn : API) (dest : Nat) (args : List Nat)
  | captures (reg : Nat) (fields : List Nat)
  | close | loopStart | stopOnNone | loopEnd | backEdge | ret
  | flag (b : Bool)
  | cancelIf (reg value : Nat)
  | bounds (lo hi : Nat)
  | arity (n : Nat)
  | drop (reg : Nat)
  deriving DecidableEq

structure Blocks where
  parent : List Op
  worker : List Op
  mapper : List Op
  cleanup : List Op
  offer : List Op
  remove : List Op
  shutdown : List Op
  deriving DecidableEq

structure Parameters where
  first : Nat
  second : Nat
  full : Nat
  closed : Nat
  cancel : Nat
  lost : Bool
  orphan : Nat
  last : Nat
  dropLast : Bool

/-- The supported seven blocks. Validate the entire loop, capture order,
guard lifetimes, Vec collector, auxiliary join and all queue wrappers. -/
def layout (p : Parameters) : Blocks :=
  ⟨[.ticket 5 p.first, .call .offer 3 [4,5],
    .ticket 8 p.second, .call .offer 6 [7,8],
    .ticket 11 p.full, .call .offer 9 [10,11], .close,
    .ticket 14 p.closed, .call .offer 12 [13,14],
    .call .mutex 16 [17], .call .arc 15 [16],
    .arity 2, .call .barrier 19 [], .call .arc 18 [19],
    .call .vec 20 [], .bounds 0 2, .call .rangeIter 21 [22],
    .loopStart, .call .next 24 [25], .stopOnNone,
    .call .clone 27 [28], .call .clone 29 [30], .captures 34 [27,29],
    .call .spawn 33 [34], .call .push 31 [32,33], .drop 29, .drop 27,
    .backEdge, .loopEnd, .call .handles 37 [38], .captures 39 [],
    .call .map 36 [37,39], .call .collect 35 [36],
    .call .deref 47 [48], .call .lock 45 [46], .call .unwrapResult 44 [45],
    .call .mutable 42 [43], .call .remove 40 [41], .drop 44,
    .ticket 53 p.orphan, .call .offer 51 [52,53], .captures 57 [49],
    .call .spawn 56 [57], .call .join 55 [56], .call .unwrapResult 54 [55],
    .ticket 62 p.last, .flag false, .call .finish 60 [61],
    .flag p.dropLast, .call .deliver 73 [74], .drop 68, .drop 35,
    .drop 20, .drop 18, .drop 15, .ret],
   [.call .deref 11 [12], .call .lock 9 [10], .call .unwrapResult 8 [9],
    .call .mutable 6 [7], .call .remove 4 [5], .call .unwrapJob 3 [4],
    .drop 8, .call .deref 15 [16], .call .wait 13 [14],
    .cancelIf 18 p.cancel, .call .finish 21 [22,24], .flag p.lost,
    .call .deliver 25 [26], .drop 1, .ret],
   [.call .join 4 [5], .call .unwrapResult 0 [4], .drop 3, .ret],
   [.call .shutdown 0 [3], .ret],
   [.call .replace 6 [7,9], .call .send 5 [6,10,11], .ret],
   [.call .replace 5 [6,8], .call .take 4 [5,9], .ret],
   [.close, .call .replace 5 [6,8], .call .disconnect 4 [5], .ret]⟩

def parameters (b : Blocks) : Option Parameters := do
  let some (Op.ticket _ a) := b.parent[0]? | none
  let some (Op.ticket _ second) := b.parent[2]? | none
  let some (Op.ticket _ full) := b.parent[4]? | none
  let some (Op.ticket _ closed) := b.parent[7]? | none
  let some (Op.ticket _ orphan) := b.parent[39]? | none
  let some (Op.ticket _ last) := b.parent[45]? | none
  let some (Op.flag dropLast) := b.parent[48]? | none
  let some (Op.cancelIf _ cancel) := b.worker[9]? | none
  let some (Op.flag lost) := b.worker[11]? | none
  some ⟨a,second,full,closed,cancel,lost,orphan,last,dropLast⟩

def compile (p : Parameters) : Program where
  producer := [.send p.first,.send p.second,.send p.full,.close,.send p.closed]
  workers := 2
  parties := 2
  launch := [.shareMutex,.shareBarrier,.spawn 0,.spawn 1]
  receiver := [.lock,.take,.unlock,.wait,.finish p.cancel,.deliver p.lost]
  collect := [.join 0,.join 1,.lock,.probe,.unlock]
  cleanup := [.spawn 2,.disconnect,.join 2]
  disconnectJob := p.orphan
  finalJob := p.last
  dropLast := p.dropLast

def checked (b : Blocks) : Option Program := do
  let p ← parameters b
  if b = layout p then some (compile p) else none

/-- Independent source observations use dequeue order. A child returns
the value of its own dequeued job, and map(join).collect preserves handle
order. Local job computation after the barrier is pure. -/
def observe (p : Parameters) (firstLeft : Bool) : Report :=
  let reply := fun x : Nat =>
    if x = p.cancel then (none, some x) else (if p.lost then none else some x, none)
  let a := reply p.first
  let b := reply p.second
  ⟨[none,none,some p.full,some p.closed], if firstLeft then [a,b] else [b,a],
    none,none,[p.orphan],(if p.dropLast then none else some p.last,none)⟩

def SourceReturns (b : Blocks) (s : Schedule) (fault : Option Failure) (r : Report) :=
  s.legal ∧ fault = none ∧ ∃ p, b = layout p ∧
    r = observe p (decide (s.left.dequeue < s.right.dequeue))

theorem compute (p : Parameters) (order : Bool) :
    execute (compile p) order = .ok (observe p order) := by
  have parsed : decode (compile p) = some ⟨p.first,p.second,p.full,p.closed,p.cancel,p.lost⟩ := rfl
  unfold execute
  rw [parsed]
  cases order <;> cases hl : p.lost <;> cases hd : p.dropLast <;>
    simp [run, work, compile, observe, hl, hd, core_queue.send, core_queue.take,
      unwrapJob, core_queue.finish, core_queue.deliver, core_queue.disconnect, QueueProof.contents]
  all_goals split <;> simp_all
  all_goals split <;> simp_all

theorem exact_layout (p : Parameters) : checked (layout p) = some (compile p) := by
  have found : parameters (layout p) = some p := rfl
  simp [checked, found]

theorem simulation {b program} (ok : checked b = some program) (s fault r) :
    SourceReturns b s fault r ↔ Returns program s fault r := by
  constructor
  · rintro ⟨legal,clear,p,rfl,rfl⟩
    rw [exact_layout] at ok
    cases ok
    exact ⟨legal,clear,by simp only [compute,(serialization legal).1]⟩
  · rintro ⟨legal,clear,h⟩
    unfold checked at ok
    cases e : parameters b with
    | none => simp [e] at ok
    | some p =>
      by_cases eq : b = layout p
      · subst b
        have link := exact_layout p
        unfold checked at link
        rw [link] at ok
        cases ok
        simp only [compute,(serialization legal).1] at h
        exact ⟨legal,clear,p,rfl,(Aeneas.Std.Result.ok_injective h).symm⟩
      · simp [e,eq] at ok

end Aeneas.Concurrent.PoolLayout
