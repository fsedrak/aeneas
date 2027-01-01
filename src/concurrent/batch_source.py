"""Read a batch crate directly from Charon. Follow expression dependencies
and closure fields. No local numbers outside the signature ABI are assumed.
"""
import json
from pathlib import Path
import sys
from extract import path, local, require, ARC, MUTEX, SPAWN, JOIN, UNWRAP

QUEUE = "alloc::collections::vec_deque::"
BARRIER = "std::sync::barrier::"
ITER = "core::iter::traits::iterator::Iterator::"
VEC = "alloc::vec::"


def read(filename):
    doc = json.loads(Path(filename).read_text())
    require(not doc["has_errors"], "Charon errors")
    crate = doc["translated"]
    functions = {f["Ok"]["def_id"]: f["Ok"] for f in crate["fun_decls"] if "Ok" in f}
    types = {t["Ok"]["def_id"]: path(t["Ok"]) for t in crate["type_decls"] if "Ok" in t}
    root = crate["crate_name"]
    config = {}
    events = {"parent": [], "worker": [], "mapper": []}

    def resolve(suffix, key):
        def accepts(f):
            if not f["item_meta"]["is_local"] or f["signature"]["is_unsafe"]:
                return False
            if key is None:
                return f["src"] == "Normal" and path(f) == root+"::"+suffix
            if not path(f).endswith("::"+suffix):
                return False
            t = f["signature"]["inputs"][0]["Untagged"]
            if "Ref" in t:
                t = t["Ref"][1]["Untagged"]
            return t["Adt"]["id"] == key
        f, = filter(accepts, functions.values())
        return f["body"]["Structured"]["body"]

    def visit(role, block, inputs):
        slots = dict(enumerate(inputs, 1))
        emit = events[role].append

        def place(p):
            if "Local" in p["kind"]:
                return slots[local(p)]
            base, projection = p["kind"]["Projection"]
            value = place(base)
            if projection == "Deref":
                return value
            tag, index = projection["Field"]
            require(tag is None and isinstance(value, list), "invalid field")
            return value[index]

        def arg(x):
            if "Move" in x:
                p = x["Move"]
                value = place(p)
                if "Local" in p["kind"]:
                    slots[local(p)] = "dead"
                return value
            if "Copy" in x:
                return place(x["Copy"][0])
            kind, n = x["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
            require(kind == "Usize" and n.isdecimal(), "expected usize")
            return ".literal "+str(int(n))

        def assign(rhs):
            if "Ref" in rhs:
                return place(rhs["Ref"]["place"])
            if "Use" in rhs:
                return arg(rhs["Use"][0])
            ty, args = rhs["Aggregate"]
            key = ty["Adt"][0]["id"]
            fields = list(map(arg, args))
            if types[key] == "core::ops::range::Range":
                require(fields[0] == ".literal 0", "range must begin at zero")
                return ("range", fields[1])
            if not types[key]:
                return fields
            return (key, fields)

        def invoke(call):
            regular = call["func"]["Regular"]
            f = functions[regular["kind"]["Fun"]]
            name = path(f)
            require(call["safety"] == "Inherit" and
                    f["item_meta"]["is_local"] == name.startswith(root+"::"), "callee")
            args = list(map(arg, call["args"]))
            def match(expected, result, event=None):
                require(args == expected, "bad operands to "+name)
                if event:
                    emit(event)
                return result
            if name == QUEUE+"len":
                return match(["jobs"], "len")
            if name in ("core::cmp::impls::min", "core::cmp::min"):
                args.remove("len")
                bound, = args
                return ("cut", bound)
            if name == QUEUE+"split_off":
                job, (kind, bound) = args
                require(job == "jobs" and kind == "cut", "invalid split")
                config["capacity"] = bound
                emit("admit")
                return "rejected"
            if name == MUTEX+"::new":
                return match(["jobs"], "mutex")
            if name == BARRIER+"new":
                config["barrier"], = args
                return "barrier"
            if name == ARC+"::new":
                if args == ["mutex"]:
                    emit("share")
                    return "queueArc"
                return match(["barrier"], "gateArc")
            if name == VEC+"new":
                return match([], "handles")
            if name == "core::iter::traits::collect::into_iter":
                (kind, n), = args
                require(kind == "range", "missing range")
                config["count"] = n
                return "iterator"
            if name == "core::iter::range::next":
                return match(["iterator"], "next", "next")
            if name == ARC+"::clone":
                return {("queueArc",): "cell", ("gateArc",): "gate"}[tuple(args)]
            if name == SPAWN:
                (key, fields), = args
                require(key == regular["generics"]["types"][0]["Untagged"]["Adt"]["id"], "spawn type")
                require(sorted(fields) == ["cancel","cell","gate","lose"], "missing capture")
                visit("worker", resolve("call_once", key), [fields, []])
                emit("spawn")
                return "handle"
            if name == VEC+"push":
                return match(["handles", "handle"], "unit", "push")
            if name == VEC+"into_iter":
                return match(["handles"], "stream", "consume")
            if name == ITER+"map":
                stream, (key, fields) = args
                require(stream == "stream" and not fields, "mapper")
                visit("mapper", resolve("call_mut", key), [[], ["handle"]])
                return "mapped"
            if name == ITER+"collect":
                return match(["mapped"], "answers", "collect")
            if name == ARC+"::deref":
                return {("cell",): "lock", ("gate",): "gate"}[tuple(args)]
            if name == MUTEX+"::lock":
                return match(["lock"], "locked", "lock")
            if name == MUTEX+"::deref_mut":
                return match(["guard"], "protected")
            if name == QUEUE+"pop_front":
                return match(["protected"], "job", "pop")
            if name == "core::mem::drop":
                return match(["guard"], "unit", "unlock")
            if name == BARRIER+"wait":
                return match(["gate"], "passed", "wait")
            if name == root+"::route":
                return match(["job","cancel","lose"], "answer", "route")
            if name == JOIN:
                return match(["handle"], "joined", "join")
            if name == ARC+"::try_unwrap":
                return match(["queueArc"], "unique", "unique")
            if name == MUTEX+"::into_inner":
                return match(["owned"], "inner")
            if name == UNWRAP:
                src, = args
                if src in ("inner", "joined"):
                    emit("remaining" if src == "inner" else "unwrap")
                return dict(inner="remaining", joined="answer", unique="owned", locked="guard")[src]
            raise ValueError("unexpected call "+name)

        def walk(b, loop):
            for node in b["statements"]:
                kind = node["kind"]
                if kind == "Return":
                    require(not loop and node is b["statements"][-1], "nonterminal return")
                    continue
                op, x = next(iter(kind.items()))
                if op in ("StorageLive","StorageDead","Borrowck"):
                    continue
                if op == "Assign":
                    slots[local(x[0])] = assign(x[1])
                elif op == "Call":
                    slots[local(x["dest"])] = invoke(x["call"])
                elif op == "Loop":
                    require(not loop and role == "parent", "nested loop")
                    walk(x, True)
                elif op == "Switch":
                    data = x["data"]
                    require(loop and place(data["scrutinee"]["Discriminant"]) == "next"
                            and data["fallback"] is None, "unsupported switch")
                    arms = {tag["Untagged"]["kind"]["Discriminant"][1]:
                            [s["kind"] for s in x["branches"][idx]["statements"]
                             if not any(t in s["kind"] for t in ("StorageLive","StorageDead","Borrowck"))]
                            for tag, idx in data["branches"]}
                    require(arms == {0:[{"Break":0}],1:[]}, "iterator edges")
                    emit("range")
                elif op == "Continue" and x == 0 and loop:
                    emit("repeat")
                elif op == "Drop":
                    if place(x["place"]) == "guard":
                        emit("unlock")
                else:
                    raise ValueError("unsupported effect "+op)
        walk(block, False)
        expected = ["rejected","answers","remaining"] if role == "parent" else "answer"
        require(slots[0] == expected, "incorrect return")

    visit("parent", resolve("run_pool", None), [".workers",".capacity","jobs","cancel","lose"])
    print("-- Generated by src/concurrent/batch_source.py\nmodule\npublic import Aeneas.Concurrent.BatchProof")
    print("@[expose] public section\nopen Aeneas.Concurrent.Batch\nnamespace extracted_batch")
    print("def source : Source where")
    for name in ("count","capacity","barrier"):
        value = config[name]
        require(value in (".workers",".capacity") or value.startswith(".literal "), "bound")
        print("  "+("cap" if name=="capacity" else name)+" := "+value)
    for name, flow in events.items():
        print("  "+name+" := ["+", ".join("."+e for e in flow)+"]")
    print("end extracted_batch")


if __name__ == "__main__":
    read(sys.argv[1])
