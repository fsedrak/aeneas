-- Independent import from Charon via src/concurrent/source.py
module
public import Aeneas.Concurrent.Certificate
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Validation
namespace direct
def source : Source := ⟨0#u64, [.lock 0, .read, .add 1#u64, .store, .release],
  [.lock 0, .read, .add 1#u64, .store, .release], [false, true]⟩
end direct
