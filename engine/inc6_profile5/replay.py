# Archive, dispatch, reweighting and execution checks from ONECOVER/raw_audit.py.
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q

EMPTY = frozenset()


def _require(b, why):
    if not b:
        raise ValueError("raw audit: " + why)


def _fields(o, labels):
    _require(type(o) is dict and o.keys() == set(labels.split()), labels)


def _price(x):
    from .syntax import num
    return num(x)


def _names(seq):
    _require(type(seq) is list and all(type(x) is str and x for x in seq)
             and len(seq) == len(set(seq)), "name list")
    return frozenset(seq)


def _readings(histories, banned, rows):
    for y in histories:
        for b in [None, *banned]:
            mass, price = Q(0), None
            for F, K, x, c in rows:
                if b not in F and y.isdisjoint(K):
                    mass += x
                    price = c if price is None else min(c, price)
            yield (y, b), (mass, price)


def _restore(d, ids, original, by_id):
    _fields(original, "cost x fail cool tasks")
    _require(type(ids) is list and len(ids) == len(d["demands"]), "request count")
    use, fail, cool, tasks, cost = set(), set(), set(), set(), Q(0)
    for (src, dst), section in zip(d["demands"], ids):
        _require(type(section) is list and section, "empty arc list")
        seen, curr = {src}, src
        for name in section:
            _require(type(name) is str and name in by_id, "arc id")
            arc = by_id[name]
            _require(curr == arc["src"] and arc["dst"] not in seen, "path")
            curr = arc["dst"]
            seen.add(curr)
            ch = arc.get("channel")
            if ch is not None:
                _require(ch not in use, "repeated channel")
                use.add(ch)
            fail.update(arc.get("fail", ()))
            cool.update(arc.get("cool", ()))
            tasks.update(arc.get("tasks", ()))
            cost += Q(arc["cost"])
        _require(curr == dst, "destination")
    _require(use.issuperset(d.get("must", ())), "missing channel")
    _require(_names(original["fail"]) == fail and _names(original["cool"]) == cool
             and _names(original["tasks"]) == tasks and _price(original["cost"]) == cost,
             "effect or price mismatch")
    x = _price(original["x"])
    _require(x > 0, "nonpositive table weight")
    return (frozenset(fail), frozenset(cool), x, cost), tasks


def _execution(rule, policy, rows):
    _fields(policy, "nodes days")
    levels, nodes = rule["layers"], policy["nodes"]
    _require(type(policy["days"]) is int and policy["days"] == len(levels), "days")
    _require(type(nodes) is list and nodes and all(type(v) is dict for v in nodes), "policy")
    # Memoize maximum attained cost independently per hidden state, memory
    # and previous cooldown. The controller only sees (memory, observation).
    live = {(s, 0, EMPTY): Q(0) for s in rule["initial"]}
    day, read = {}, defaultdict(set)
    for t, level in enumerate(levels):
        nxt = {}
        for (s, ptr, old), acc in live.items():
            _require(day.setdefault(ptr, t) == t, "memory shared across dates")
            state = level[s]
            signal = state["obs"]
            read[ptr].add(signal)
            choice = nodes[ptr].get(signal)
            _require(type(choice) is list and len(choice) == 2 and
                     all(type(x) is int for x in choice), "decision")
            row, dest = choice
            _require(0 <= row < len(rows) and
                     (dest == -1 if t+1 == len(levels) else 0 <= dest < len(nodes)), "target")
            fail, cool, x, price = rows[row]
            _require(state["ban"] not in fail and cool.isdisjoint(old), "forbidden row")
            legal = False
            for edge in state["edges"]:
                if ("cool" in edge and set(edge["cool"]) != cool or
                        "fail" in edge and set(edge["fail"]) != fail):
                    continue
                legal = True
                value = acc + price + Q(edge.get("fee", 0))
                successor = edge["to"], dest, cool
                nxt[successor] = max(value, nxt.get(successor, value))
            _require(legal, "no compatible edge")
        live = nxt
    _require(len(day) == len(nodes) and all(read[i] == v.keys() for i, v in enumerate(nodes)),
             "unreachable branch")
    return max(live.values())


def inspect(d, a, n, ledger):
    _fields(a, "n plan archive audit")
    _require(type(a["n"]) is int and n == a["n"], "original count")
    _require(type(a["audit"]) is list and len(a["audit"]) == len(ledger), "column count")
    pending = set(ledger)
    for col in a["audit"]:
        _fields(col, "y ban mass cost")
        key = _names(col["y"]), col["ban"]
        _require(key in pending, "invalid or duplicate column")
        pending.remove(key)
        _require(ledger[key] == (_price(col["mass"]), None if col["cost"] is None
                                 else _price(col["cost"])), "original ledger")
    p, archive = a["plan"], a["archive"]
    if p is None:
        _require(archive == [], "negative archive")
        return True
    _fields(p, "value rows assignment bans policy")
    _require(type(archive) is list and type(p["rows"]) is list and p["bans"] == d["bans"]
             and 1 <= len(archive) == len(p["rows"]) <= d["H"], "table")
    by_id = {e["id"]: e for e in d["arcs"]}
    rows, tasks, actual = [], set(), set()
    for ids, line in zip(archive, p["rows"]):
        row, needed = _restore(d, ids, line, by_id)
        rows.append(row)
        tasks.update(needed)
        actual.add(tuple(map(tuple, ids)))
    _require(len(actual) == len(rows), "repeated row")
    for I, bound in d.get("limits", ()):
        _require(len({tuple(r[i] for i in I) for r in actual}) <= bound, "projection")
    assignment = p["assignment"]
    _require(type(assignment) is dict and assignment.keys() == tasks, "task union")
    for task, pool in assignment.items():
        _require(pool in d["eligible"][task], "ineligible assignment")
    for pool, used in Counter(assignment.values()).items():
        _require(used <= d["pools"][pool], "capacity")
    _require(dict(_readings({y for y, _ in ledger}, d["bans"], rows)) == ledger, "selected ledger")
    value = _execution(d["rule"], p["policy"], rows)
    _require(_price(p["value"]) == value and (d.get("B") is None or value <= Q(d["B"])),
             "guarantee or budget")
    return True

