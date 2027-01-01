"""Independent check of a prepared reduction, without calling its planner.

The caller validates the front and applies hz_common.caps to the new graph
before invoking this check. Charges include arc scans, propagation and group
checks. The existing reverse leaf routine is charged for input/output, not
for individual internal operations.
"""
from collections import defaultdict, deque
from control5.hz_common import Limit, blob, need
from control5.raw_audit import _reverse, _bisect


def audit(c):
    d, r, q = c.original, c.path, c.quote
    cost = 0

    def pay(n=1):
        nonlocal cost
        cost += n
        if cost > 1_000_000:
            raise Limit("reverse reduction audit >1000000")

    def header(x):
        return {k: v for k, v in x.items()
                if k not in ("tree", "arcs", "demands", "limits")}

    need(blob(header(d)) == blob(header(r)), "changed contract")
    D, order = d["demands"], c.order
    n = len(D)
    need(type(order) is list and all(type(i) is int for i in order)
         and sorted(order) == list(range(n)) and blob(order) == blob(q["order"]),
         "leaf bijection")
    need(blob(r["demands"]) == blob([D[i] for i in order]), "demand permutation")

    def old_tree(x):
        pay()
        if type(x) is int:
            need(0 <= x < n, "tree index")
            return order[x]
        need(type(x) is list and len(x) == 2, "binary tree")
        return [old_tree(y) for y in x]

    source_tree = d.get("tree")
    if source_tree is None:
        source_tree = _bisect(0, n)
    need(blob(old_tree(r["tree"])) == blob(source_tree), "changed join tree")

    # Verify every occurrence, including arcs outside all demand corridors.
    erased = q["removed"]
    need(type(erased) is list and all(type(x) is str and x for x in erased)
         and erased == sorted(set(erased)), "erased names")
    erased = set(erased)
    need(erased.isdisjoint(d.get("must", ())), "erased mandatory name")
    need(len(r["arcs"]) == len(d["arcs"]), "arc count")
    out, back = defaultdict(list), defaultdict(list)
    for e, f in zip(d["arcs"], r["arcs"]):
        pay()
        a, b, name = e["src"], e["dst"], e.get("channel")
        want = e
        if name in erased:
            want = e.copy()
            del want["channel"]
        need(blob(want) == blob(f), "changed arc")
        if erased:
            out[a].append(b)
            back[b].append((a, name))

    # For each demand propagate the union of labels on suffix walks from
    # the sink backwards. Absence from the dictionary means no suffix yet,
    # distinct from an existing suffix that uses no erased name.
    owner = {}
    if erased:
        for i, (s, t) in enumerate(D):
            forward = [s]
            reached = {s}
            for x in forward:
                pay(1 + len(out[x]))
                for y in out[x]:
                    if y not in reached:
                        reached.add(y)
                        forward.append(y)
            if t not in reached:
                continue
            index = {}
            suffix = {t: 0}
            todo, queued = deque([t]), {t}
            while todo:
                y = todo.popleft()
                queued.remove(y)
                pay(1 + len(back[y]))
                for x, name in back[y]:
                    if x not in reached:
                        continue
                    m = suffix[y]
                    if name in erased:
                        need(owner.setdefault(name, i) == i, "shared name")
                        bit = 1 << index.setdefault(name, len(index))
                        need(not m & bit, "name repeated along a walk")
                        m |= bit
                    if x not in suffix or m & ~suffix[x]:
                        suffix[x] = suffix.get(x, 0) | m
                        if x not in queued:
                            queued.add(x)
                            todo.append(x)
                    if len(suffix) * len(index) > 64_000_000:
                        raise Limit("reverse private bitsets")
    need(set(owner) == erased, "unwitnessed erasure")

    # Never use a capped menu multiplicity to infer a constant coordinate.
    counts = {}

    def count(i):
        if i not in counts:
            pay(len(r["arcs"]))
            data = _reverse(r["arcs"], *D[i])
            pay(len(data))
            counts[i] = sum(v[0] for v in data.values())
        return counts[i]

    active = {j: (set(I), b) for j, (I, b) in enumerate(d.get("limits", []))}
    for why in q["eliminated"]:
        need(type(why) is list and len(why) >= 2 and type(why[0]) is int
             and why[0] in active, "projection witness")
        j, kind = why[:2]
        A, b = active.pop(j)  # self and earlier deletions cannot be used
        pay(1 + len(A))
        if kind == "H":
            need(len(why) == 2 and b >= d["H"], "row bound")
        elif kind == "constant":
            need(len(why) == 2 and b >= 1 and all(count(i) == 1 for i in A),
                 "constant projection")
        else:
            need(kind == "cover" and len(why) == 4, "unknown projection rule")
            groups, leaves = why[2:]
            need(all(type(v) is list and all(type(k) is int for k in v)
                     and len(v) == len(set(v)) for v in (groups, leaves))
                 and set(leaves) <= A, "projection factors")
            uncovered, upper = set(A), 1
            for k in groups:
                need(k in active, "circular projection argument")
                T, bound = active[k]
                pay(1 + len(T))
                uncovered -= T
                upper = min(b + 1, upper * bound)
            for i in leaves:
                upper = min(b + 1, upper * count(i))
            need(upper <= b and all(count(i) == 1 for i in uncovered - set(leaves)),
                 "insufficient projection cover")

    need(blob(q["caps"]) == blob(r["limits"]) and len(active) == len(r["limits"]),
         "projection inventory")
    for (A, b), (I, bound) in zip(active.values(), r["limits"]):
        pay(1 + len(A))
        need(type(bound) is int and bound == b and type(I) is list and I
             and all(type(i) is int and 0 <= i < n for i in I)
             and I == sorted(set(I)), "retained group")
        kept = {order[i] for i in I}
        need(kept <= A and all(count(i) == 1 for i in A - kept),
             "lost variable projection")
    return cost
