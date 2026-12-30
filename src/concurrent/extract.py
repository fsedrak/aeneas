#!/usr/bin/env python3
"""Concurrent LLBC lowering for Aeneas. Only normal, straight-line paths are accepted."""
import argparse
import copy
import json
from pathlib import Path
import subprocess
import tempfile

U64 = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U64"}}}}
ARC = "alloc::rcs::arc"
MUTEX = "std::sync::poison::mutex"
SPAWN = "std::thread::functions::spawn"
JOIN = "std::thread::join_handle::join"
UNWRAP = "core::result::unwrap"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def path(fn):
    node, parts = fn["item_meta"]["name"], []
    while node:
        part = node["Untagged"]
        if "Ident" in part["elem"]:
            parts.append(part["elem"]["Ident"][0])
        node = part["parent"]
    return "::".join(reversed(parts))


def check_literal(arg):
    c = arg["Const"]["Untagged"]
    require(c["ty"] == U64, "expected u64 constant")


def local(place):
    return place["kind"]["Local"]


def deref(place):
    base, projection = place["kind"]["Projection"]
    require(projection == "Deref", "unsupported projection")
    return local(base)


def instructions(fn):
    require(not fn["signature"]["is_unsafe"], "unsafe function")
    block = fn["body"]["Structured"]["body"]["statements"]
    require(block[-1]["kind"] == "Return", "expected a normal return")
    for statement in block[:-1]:
        kind = statement["kind"]
        require(isinstance(kind, dict), f"unsupported control flow: {kind}")
        tag, payload = next(iter(kind.items()))
        if tag in ("StorageLive", "StorageDead", "Borrowck"):
            continue
        require(tag in ("Call", "Assign", "Drop"), f"unsupported statement: {tag}")
        yield tag, payload, statement


class Lower:
    """Track the unique allocation, captures, handle moves and guard lifetimes."""

    def __init__(self, crate):
        self.crate = crate
        self.fns = {r["Ok"]["def_id"]: r["Ok"] for r in crate["fun_decls"] if "Ok" in r}
        self.closures = {}
        for f in self.fns.values():
            if (f["item_meta"]["is_local"] and path(f).endswith("::call_once")
                    and isinstance(f["body"], dict) and "Structured" in f["body"]):
                ty = f["body"]["Structured"]["locals"]["locals"][1]["ty"]
                key = ty["Untagged"]["Adt"]["id"]
                require(key not in self.closures, "ambiguous closure")
                self.closures[key] = f

    def call(self, item):
        call = item["call"]
        fn = call["func"]["Regular"]
        callee = self.fns[fn["kind"]["Fun"]]
        require(not callee["item_meta"]["is_local"], "unknown local call")
        require(call["safety"] == "Inherit", "unsafe or unchecked call")
        arg, = call["args"]
        return path(callee), arg, local(item["dest"]), fn["generics"]

    def section(self, key):
        # One captured Arc. Track the guard from unwrap to the actual normal-path
        # drop, including the write-back through DerefMut (erased by pure extraction).
        fn = self.closures[key]
        env = {}
        guard = ptr = result = expression = None
        released = stored = False
        for tag, item, stmt in instructions(fn):
            if tag == "Drop":
                slot = local(item["place"])
                if slot == guard:
                    require(stored and not released, "guard dropped before write-back")
                    released = True
                else:
                    require(slot == 1 and released, "unexpected worker drop")
            elif tag == "Call":
                name, arg, dst, _ = self.call(item)
                expected, value = {
                    ARC+"::deref": ("arc", "mutex"),
                    MUTEX+"::lock": ("mutex", "lock"),
                    UNWRAP: ("lock", "guard"),
                    MUTEX+"::deref_mut": ("guard", "ptr"),
                }[name]
                require(env[local(arg["Move"])] == expected, "wrong mutex or guard")
                if value == "guard":
                    require(guard is None, "multiple critical sections")
                    guard = dst
                if value == "ptr":
                    require(ptr is None and not released, "invalid mutable borrow")
                    ptr = dst
                env[dst] = value
            else:
                dst, rhs = item
                if "Ref" in rhs:
                    src = rhs["Ref"]["place"]
                    if "Local" in src["kind"]:
                        require(local(src) == guard and not released, "wrong guard")
                        val = "guard"
                    else:
                        base, proj = src["kind"]["Projection"]
                        if proj == {"Field": [None, 0]}:
                            require(local(base) == 1, "unexpected capture")
                            val = "arc"
                        else:
                            val = env[deref(src)]
                    env[local(dst)] = val
                elif "BinaryOp" in rhs:
                    op, old, amount = rhs["BinaryOp"]
                    require(op == {"Add": "Panic"}, "expected checked addition")
                    check_literal(amount)
                    require(ptr is not None and deref(old["Copy"][0]) == ptr
                            and expression is None and not released, "invalid guarded read")
                    result, expression = local(dst), stmt
                elif "Use" in rhs:
                    require(expression is not None and deref(dst) == ptr and not stored
                            and local(rhs["Use"][0]["Move"]) == result, "unexpected store")
                    stored = True
                else:
                    require(local(dst) == 0 and rhs["Aggregate"][1] == [], "unexpected assignment")
        require(released, "missing normal-path guard drop")
        return expression

    def lower(self, entry):
        name = self.crate["crate_name"] + "::" + entry
        matches = [f for f in self.fns.values() if f["src"] == "Normal" and path(f) == name]
        require(len(matches) == 1, "expected exactly one top-level entry function")
        root, = matches
        sig = root["signature"]
        require(not sig["inputs"] and sig["output"] == U64, "expected fn() -> u64")
        env, workers, joins, clones = {}, [], [], []
        initial = guard = None
        released = False
        for tag, item, stmt in instructions(root):
            if tag == "Drop":
                slot = local(item["place"])
                if slot == guard:
                    require(not released, "duplicate guard drop")
                    released = True
                else:
                    require(slot not in env or env[slot] == "arc", "dropped live handle or result")
                continue
            if tag == "Assign":
                target, rhs = item
                dst = local(target)
                if "Ref" in rhs:
                    p = rhs["Ref"]["place"]
                    value = env[local(p) if "Local" in p["kind"] else deref(p)]
                elif "Aggregate" in rhs:
                    ty, captures = rhs["Aggregate"]
                    capture, = captures
                    token = env.pop(local(capture["Move"]))
                    require(token in clones, "expected a clone of the shared Arc")
                    value = ("closure", ty["Adt"][0]["id"])
                elif "Use" in rhs:
                    arg = rhs["Use"][0]
                    if "Move" in arg:
                        value = env.pop(local(arg["Move"]))
                    else:
                        p = arg["Copy"][0]
                        if "Local" in p["kind"]:
                            value = env[local(p)]
                        else:
                            require(env[deref(p)] == "view" and not released, "unlocked read")
                            value = "observed"
                else:
                    raise ValueError("unsupported parent assignment")
            else:
                name, arg, dst, generics = self.call(item)
                if name == MUTEX+"::new":
                    require(initial is None, "multiple mutex allocations")
                    check_literal(arg)
                    initial, value = stmt, "new"
                else:
                    src = env.pop(local(arg["Move"]))
                    if name == ARC+"::clone":
                        require(src == "arc", "clone of different allocation")
                        value = ("clone", len(clones))
                        clones.append(value)
                    elif name == SPAWN:
                        key = generics["types"][0]["Untagged"]["Adt"]["id"]
                        require(src == ("closure", key) and len(workers) < 2 and not joins,
                                "unexpected spawn or capture")
                        value = ("handle", len(workers))
                        workers.append(self.section(key))
                    elif name == JOIN:
                        require(len(workers) == 2 and src[0] == "handle", "invalid join")
                        value = ("joined", src[1])
                    elif name == UNWRAP and src[0] == "joined":
                        joins.append(src[1])
                        value = "unit"
                    else:
                        expected, value = {
                            ARC+"::new": ("new", "arc"),
                            ARC+"::deref": ("arc", "mutex"),
                            MUTEX+"::lock": ("mutex", "lock"),
                            UNWRAP: ("lock", "guard"),
                            MUTEX+"::deref": ("guard", "view"),
                        }[name]
                        require(src == expected, "incorrect parent data flow")
                        if value == "lock":
                            require(sorted(joins) == [0, 1] and guard is None,
                                    "final lock must follow both successful joins")
                        if value == "guard":
                            guard = dst
            env[dst] = value
        require(released and env[0] == "observed" and len(clones) == 2,
                "expected return of the protected value after joining both workers")
        return root, initial, workers, joins


def project(document, entry):
    """Produce ordinary LLBC functions. Keep the original checked operation and spans."""
    require(not document["has_errors"], "Charon reported errors")
    crate = document["translated"]
    require(crate["preset"] == "Aeneas", "use Charon with the Aeneas preset")
    root, initial, workers, joins = Lower(crate).lower(entry)
    for table in ("type_decls", "trait_impls", "trait_decls", "global_decls", "fun_decls",
                  "ordered_decls", "short_names", "assoc_item_names"):
        crate[table] = []
    crate["entry_point"] = None
    crate["crate_name"] = "sections"
    for idx, stmt in enumerate([initial] + workers):
        fn = copy.deepcopy(root)
        fn["def_id"] = idx
        meta = fn["item_meta"]
        meta["source_text"] = None
        meta["span"] = stmt["span"]
        ident = meta["name"]["Untagged"]
        ident["parent"]["Untagged"]["elem"]["Ident"][0] = "sections"
        ident["elem"]["Ident"][0] = ["initial", "left", "right"][idx]
        body = fn["body"]["Structured"]
        body["bound_body_regions"] = 0
        body["span"] = stmt["span"]
        body["comments"] = []
        slots = body["locals"]["locals"]
        slots[0]["span"] = stmt["span"]
        del slots[1:]
        body["locals"]["arg_count"] = int(idx != 0)

        def place(n):
            return {"kind": {"Local": n}, "ty": U64}

        if idx:
            fn["signature"]["inputs"] = [U64]
            slots.append(dict(slots[0], index=1, name="snapshot"))
            rhs = copy.deepcopy(stmt["kind"]["Assign"][1])
            rhs["BinaryOp"][1] = {"Move": place(1)}
        else:
            rhs = {"Use": [stmt["kind"]["Call"]["call"]["args"][0], "Yes"]}
        ops = [{"StorageLive": 0}, {"Assign": [place(0), rhs]}, "Return"]
        body["body"] = dict(body["body"], span=stmt["span"], statements=[
            dict(stmt, id=i, kind=k, comments_before=[]) for i, k in enumerate(ops)])
        crate["fun_decls"].append({"Ok": fn})
        crate["ordered_decls"].append({"Fun": {"NonRec": idx}})
    return joins


def compile_rust(source, entry, dest):
    """Run the pass between Charon's borrow-checked LLBC and Aeneas symbolic execution."""
    require(source.stem.isascii() and source.stem.isidentifier(), "expected a Rust module name")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        raw = tmp / "input.llbc"
        subprocess.run(["charon", "rustc", "--preset=aeneas", "--no-dedup-serialized-ast",
                        f"--dest-file={raw}", "--", "--crate-type", "lib", "--edition",
                        "2021", source.name], cwd=source.parent, check=True)
        doc = json.loads(raw.read_text())
        try:
            joins = project(doc, entry)
        except KeyError as exc:
            raise ValueError(f"unexpected LLBC shape or call ({exc})") from exc
        reduced = tmp / "sections.llbc"
        reduced.write_text(json.dumps(doc))
        subprocess.run(["aeneas", "-backend", "lean", str(reduced), "-dest", str(tmp)],
                       check=True)
        lean = (tmp / "Sections.lean").read_text()
        require("sorry" not in lean and "axiom " not in lean, "incomplete extraction")
        require(entry.isascii() and entry.isidentifier(), "invalid entry name")
        # One shared allocation, two closures in spawn order, two successful
        # joins and a read of that allocation. All are checked before projection.
        model = f"""-- Generated by src/concurrent/extract.py from {source.name}
module
public import Aeneas.Concurrent.Sections
public import Aeneas.Concurrent.Joined
@[expose] public section

namespace direct

def {entry} : Aeneas.Concurrent.Joined where
  initial := sections.initial
  left := sections.left
  right := sections.right
  joinRightFirst := {str(bool(joins[0])).lower()}

end direct
"""
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "Sections.lean").write_text(lean)
        (dest / "Direct.lean").write_text(model)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--entry", required=True)
    parser.add_argument("--dest", type=Path, required=True)
    args = parser.parse_args()
    try:
        compile_rust(args.source.resolve(), args.entry, args.dest)
    except (KeyError, TypeError, IndexError, ValueError, AttributeError) as exc:
        parser.error(f"unsupported concurrent LLBC in {args.entry}: {exc}")
