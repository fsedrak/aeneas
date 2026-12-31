import Aeneas.Concurrent.Witness
import Aeneas.Concurrent.Places

open Aeneas.Concurrent.Validation Aeneas.Concurrent.Layout direct

theorem accepted : validate raw witness = true := by decide +kernel

theorem refines {ts ps js owner x} (r : Prefix (decode raw) ts ps js owner x) :
    counter.Reach ts ps js owner x :=
  forward accepted linked r

theorem preserves {ops es e} (mem : ops ∈ [raw.parent, raw.first, raw.second])
    (r : SourceTrace ops es e) :
    ∃ code ∈ plan witness raw.firstKey raw.secondKey, TargetTrace code es e :=
  covered accepted mem r

#print axioms refines
#print axioms preserves
