module
public import Aeneas.Concurrent.CounterProof
@[expose] public section

open counter
namespace Aeneas.Concurrent.Counter

/-- Replay only successful steps. Blocking or a bad operation invalidates the witness. -/
def replay (body : List Op) : State → List (Option Bool) → Option State
  | s, [] => some s
  | s, a :: rest => match (machine body).step s a with
    | .move t => replay body t rest
    | _ => none

/-- Each access is locked, but both threads release the mutex after reading zero.
Both writes succeed and both joins return, yet one increment is lost. -/
theorem split_critical_section_loses_update :
    let body : List Op := [.Acquire, .Read, .Release, .Acquire, .WriteNext, .Release]
    let p : List Parent := [.Spawn false, .Spawn true, .Join false, .Join true]
    let a := some false
    let b := some true
    let trace := [none, none, a, a, a, b, b, b, a, a, a, b, b, b, none, none]
    (replay body (start p 0) trace).map
      (fun s => (finished s, s.value, s.left.writes, s.right.writes)) =
        some (true, 1, 1, 1) := by
  decide +kernel

end Aeneas.Concurrent.Counter
