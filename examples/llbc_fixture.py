import json


def renumber(filename, skip_arity=None):
    """Reverse temporary IDs, keeping only the return slot and argument ABI."""
    doc = json.loads(filename.read_text())
    changed = 0
    for item in doc["translated"]["fun_decls"]:
        if "Ok" not in item:
            continue
        f = item["Ok"]
        if not f["item_meta"]["is_local"] or "Structured" not in f["body"]:
            continue
        body = f["body"]["Structured"]
        table = body["locals"]
        slots = table["locals"]
        first = table["arg_count"] + 1
        if table["arg_count"] == skip_arity:
            continue
        ids = list(range(first)) + list(reversed(range(first, len(slots))))

        def rewrite(node):
            if isinstance(node, list):
                for element in node:
                    rewrite(element)
            elif isinstance(node, dict):
                for key, value in node.items():
                    if key in ("Local", "StorageLive", "StorageDead") and isinstance(value, int):
                        node[key] = ids[value]
                    else:
                        rewrite(value)

        rewrite(body["body"])
        for slot in slots:
            slot["index"] = ids[slot["index"]]
        slots.sort(key=lambda slot: slot["index"])
        changed += ids != sorted(ids)
    if changed < 3:
        raise RuntimeError("expected at least three renumbered bodies")
    filename.write_text(json.dumps(doc))
