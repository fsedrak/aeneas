"""Independent import of the two-worker source effect fragment for Lean.
Reads Charon JSON directly. The native compiler never calls this module.
"""
import json
from pathlib import Path
import sys

from extract import Lower, instructions, local, MUTEX


def literal(value):
    kind, n = value["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
    if kind != "U64" or not n.isdecimal() or not 0 <= int(n) < 2**64:
        raise ValueError("invalid u64 literal")
    return str(int(n)) + "#u64"


def emit(raw, entry):
    document = json.loads(Path(raw).read_text())
    if document["has_errors"]:
        raise ValueError("invalid LLBC")
    reader = Lower(document["translated"])
    root, init, _, joins = reader.lower(entry)
    initial = literal(init["kind"]["Call"]["call"]["args"][0])
    bodies = []
    for tag, call, _ in instructions(root):
        if tag != "Call":
            continue
        name, _, _, tys = reader.call(call)
        if name != "std::thread::functions::spawn":
            continue
        child = reader.closures[tys["types"][0]["Untagged"]["Adt"]["id"]]
        effects = []
        guard = None
        for op, item, _ in instructions(child):
            if op == "Call":
                callee, _, slot, _ = reader.call(item)
                if callee == MUTEX + "::lock":
                    effects.append(".lock 0")
                elif callee == "core::result::unwrap":
                    guard = slot
            elif op == "Assign":
                dst, rhs = item
                if "BinaryOp" in rhs:
                    effects.extend([".read", ".add " + literal(rhs["BinaryOp"][2])])
                elif "Projection" in dst["kind"]:
                    effects.append(".store")
            elif op == "Drop" and local(item["place"]) == guard:
                effects.append(".release")
        bodies.append("[" + ", ".join(effects) + "]")
    left, right = bodies
    handles = ", ".join(str(bool(j)).lower() for j in joins)
    return f"""-- Independent import from Charon via src/concurrent/source.py
module
public import Aeneas.Concurrent.Certificate
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Validation
namespace direct
def source : Source := ⟨{initial}, {left},
  {right}, [{handles}]⟩
end direct
"""


if __name__ == "__main__":
    print(emit(sys.argv[1], sys.argv[2]), end="")
