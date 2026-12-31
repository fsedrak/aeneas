"""Independent projection of Charon's pool control and data observations.

Resolve callees, captures, register numbers, loop edges and guard scopes from
the JSON before the OCaml optimizer. Rust types, metadata, normal-path drop
glue, primitive semantics and JSON decoding remain trusted.
"""
import json
from pathlib import Path
import sys
from extract import Lower, path, local, require, ARC, MUTEX, SPAWN, JOIN, UNWRAP

API = {
    MUTEX+"::new": "mutex", MUTEX+"::lock": "lock", MUTEX+"::deref_mut": "mutable",
    ARC+"::new": "arc", ARC+"::clone": "clone", ARC+"::deref": "deref",
    "std::sync::barrier::new": "barrier", "std::sync::barrier::wait": "wait",
    SPAWN: "spawn", JOIN: "join", UNWRAP: "unwrapResult", "core::option::unwrap": "unwrapJob",
    "alloc::vec::new": "vec", "alloc::vec::push": "push", "alloc::vec::into_iter": "handles",
    "core::iter::traits::collect::into_iter": "rangeIter", "core::iter::range::next": "next",
    "core::iter::traits::iterator::Iterator::map": "map", "core::iter::traits::iterator::Iterator::collect": "collect",
    "pool::send": "offer", "pool::take": "remove", "pool::disconnect": "shutdown",
    "pool::core_queue::finish": "finish", "pool::core_queue::deliver": "deliver",
    "pool::core_queue::send": "send", "pool::core_queue::take": "take",
    "pool::core_queue::disconnect": "disconnect", "core::mem::replace": "replace",
}


def number(arg, kind):
    signed = "Signed" if kind == "I32" else "Unsigned"
    tag, value = arg["Const"]["Untagged"]["kind"]["Integer"][signed]
    require(tag == kind and value.isdecimal(), "unexpected integer")
    return int(value)


def read(file):
    doc = json.loads(Path(file).read_text())
    require(not doc["has_errors"], "invalid LLBC")
    r = Lower(doc["translated"])
    types = {row["Ok"]["def_id"]: path(row["Ok"]) for row in r.crate["type_decls"] if "Ok" in row}
    closures = []

    def find(name, key=None):
        def matches(f):
            if not f["item_meta"]["is_local"] or path(f) != "pool::" + name:
                return False
            if key is None:
                return f["src"] == "Normal" or "InherentImpl" in f["src"]
            ty = f["signature"]["inputs"][0]["Untagged"]
            if "Ref" in ty:
                ty = ty["Ref"][1]["Untagged"]
            return ty["Adt"]["id"] == key
        f, = filter(matches, r.fns.values())
        require(not f["signature"]["is_unsafe"], "unsafe body")
        return f["body"]["Structured"]["body"]

    def events(block):
        for stmt in block["statements"]:
            k = stmt["kind"]
            if k == "Return":
                yield ".ret"
                continue
            tag, payload = next(iter(k.items()))
            if tag in ("StorageLive", "StorageDead", "Borrowck"):
                continue
            if tag == "Loop":
                yield ".loopStart"
                yield from events(payload)
                yield ".loopEnd"
            elif tag == "Switch":
                data = payload["data"]
                require(local(data["scrutinee"]["Discriminant"]) == 24 and data["fallback"] is None,
                        "expected range match")
                arms = [(x["Untagged"]["kind"]["Discriminant"][1], i) for x, i in data["branches"]]
                require(arms == [(0, 0), (1, 1)], "wrong arms")
                end, more = payload["branches"]
                require([s["kind"] for s in end["statements"]] == [{"Break": 0}]
                        and not more["statements"], "expected break on None")
                yield ".stopOnNone"
            elif tag == "Continue" and payload == 0:
                yield ".backEdge"
            elif tag == "Drop":
                yield f".drop {local(payload['place'])}"
            elif tag == "Call":
                call = payload["call"]
                fn = call["func"]["Regular"]
                callee = r.fns[fn["kind"]["Fun"]]
                name = path(callee)
                require(callee["item_meta"]["is_local"] == name.startswith("pool::"), "callee")
                args = call["args"]
                if name == SPAWN:
                    require(fn["generics"]["types"][0]["Untagged"]["Adt"]["id"] == closures[-1], "wrong closure")
                if API[name] == "barrier":
                    yield f".arity {number(args[0], 'Usize')}"
                if API[name] in ("finish", "deliver") and "Const" in args[1]:
                    yield ".flag " + str(args[1]["Const"]["Untagged"]["kind"]["Bool"]).lower()
                moves = [local(a["Move"]) for a in args if "Move" in a]
                yield f".call .{API[name]} {local(payload['dest'])} {moves}"
            elif tag == "Assign":
                dst, rhs = payload
                if "Aggregate" in rhs and "Adt" in rhs["Aggregate"][0]:
                    ty, fields = rhs["Aggregate"]
                    key = ty["Adt"][0]["id"]
                    if types[key] == "pool::Job":
                        yield f".ticket {local(dst)} {number(fields[0], 'U32')}"
                    elif types[key] == "core::ops::range::Range":
                        yield f".bounds {number(fields[0], 'I32')} {number(fields[1], 'I32')}"
                    elif types[key] == "pool::run_pool":
                        closures.append(key)
                        yield f".captures {local(dst)} {[local(a['Move']) for a in fields]}"
                elif "BinaryOp" in rhs:
                    op, operand, val = rhs["BinaryOp"]
                    require(op == "Eq", "expected equality")
                    yield f".cancelIf {local(operand['Move'])} {number(val, 'U32')}"
                elif "Use" in rhs and "Const" in rhs["Use"][0]:
                    require(rhs["Use"][0]["Const"]["Untagged"]["kind"]["Bool"] is True, "expected close")
                    yield ".close"
            else:
                raise ValueError(f"unknown control flow {tag}")

    parent = list(events(find("run_pool")))
    worker, mapper, other = closures
    blocks = [parent] + [list(events(find(name, key))) for name, key in [
        ("run_pool::call_once",worker), ("run_pool::call_mut",mapper),
        ("run_pool::call_once",other), ("send",None), ("take",None), ("disconnect",None)]]
    require(len(closures) == 3, "nested spawn")
    print("-- Generated by src/concurrent/pool_source.py\nmodule\npublic import Aeneas.Concurrent.PoolLayout")
    print("@[expose] public section\nopen Aeneas.Concurrent.PoolLayout\nnamespace extracted_pool")
    print("def source : Blocks :=\n  ⟨" + ",\n   ".join("["+",\n    ".join(ops)+"]" for ops in blocks)+"⟩")
    print("end extracted_pool")


if __name__ == "__main__":
    read(sys.argv[1])
