"""Independent raw-input check for paths + a finite rule.

Call inspect_raw(d, a, meter) after validating the input grammar. No calls into the
compiler, optimizer or proof generator. A null plan checks only the ledger
and empty archive here. Nonexistence and optimality are separate obligations.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q

EMPTY = frozenset()


def _require(b, why):
    if not b:
        raise ValueError("raw audit: " + why)


def _fields(o, labels):
    _require(type(o) is dict and o.keys() == set(labels.split()), labels)


def _price(x):
    from .uc_contract import num
    return num(x)


def _names(seq):
    _require(type(seq) is list and all(type(x) is str and x for x in seq)
             and len(seq) == len(set(seq)), "name list")
    return frozenset(seq)


def _add(table, key, n, w, c):
    if key in table:
        m, v, b = table[key]
        n, w, c = n + m, w + v, min(b, c)
    table[key] = n, w, c


def _reach(adj, x):
    seen, stack = {x}, [x]
    while stack:
        for y in adj[stack.pop()]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def _reverse(arcs, s, t, meter):
    # Remove impossible endpoints first. Within this corridor only a visited
    # vertex of the current SCC can ever be seen again while prepending arcs.
    out, back = defaultdict(set), defaultdict(set)
    for e in arcs:
        x, y = e["src"], e["dst"]
        if x != t and y != s:
            out[x].add(y)
            back[y].add(x)
    V = _reach(out, s) & _reach(back, t)
    if s not in V:
        return {}
    incoming = defaultdict(list)
    for e in arcs:
        x, y = e["src"], e["dst"]
        if x in V and y in V and x != t and y != s:
            incoming[y].append((x, e.get("channel"), Q(e["weight"]), Q(e["cost"]),
                                *(frozenset(e.get(k, ())) for k in ("fail", "cool", "tasks"))))
    comp, order = {}, []
    for v in V:
        if v not in comp:
            forward = _reach(out, v) & V
            block = frozenset(forward & _reach(back, v))
            for u in block:
                comp[u] = block
            order.append((len(forward), block))
    # For any condensed edge X -> Y strictly more vertices are reachable
    # from X. Process Y first, then X. Within an SCC process by visit count.
    buckets = {block: {} for _, block in order}
    buckets[comp[t]][t, frozenset([t]), EMPTY, EMPTY, EMPTY, EMPTY] = 1, Q(1), Q(0)
    leaf = {}
    for _, block in sorted(order, key=lambda z: z[0]):
        frontier = buckets.pop(block)
        while frontier:
            deeper = {}
            for (v, seen, use, fail, cool, tasks), (n, w, c) in frontier.items():
                if v == s:
                    _add(leaf, (use, fail, cool, tasks), n, w, c)
                    continue
                for u, channel, weight, price, F, K, E in incoming[v]:
                    meter('states')
                    if u in seen or channel in use:
                        continue
                    U = use if channel is None else use | {channel}
                    if u in block:
                        target, mark = deeper, seen | {u}
                    else:
                        target, mark = buckets[comp[u]], frozenset([u])
                    sig = u, mark, U, F | fail, K | cool, E | tasks
                    _add(target, sig, n, w * weight, c + price)
            frontier = deeper
    return leaf


def reverse_leaves(d,meter):
    """Full channel signatures. No early must filtering or deployment."""
    return [_reverse(d["arcs"], s, t, meter) for s, t in d["demands"]]


def _fits(d, tasks):
    # Alternating augmentations over pool vertices; capacities stay binary.
    held = defaultdict(set)
    for start in tasks:
        queue, parent, prev = deque([start]), {}, {}
        while queue:
            task = queue.popleft()
            for pool in d["eligible"][task]:
                if pool in parent:
                    continue
                parent[pool] = task
                if len(held[pool]) < d["pools"][pool]:
                    while True:
                        task = parent[pool]
                        held[pool].add(task)
                        if task == start:
                            break
                        pool = prev[task]
                        held[pool].remove(task)
                    break
                for x in held[pool]:
                    prev[x] = pool
                    queue.append(x)
            else:
                continue
            break
        else:
            return False
    return True


def _pins(d, leaves):
    channels, emitters = defaultdict(set), defaultdict(set)
    for i, L in enumerate(leaves):
        for U, _, _, E in L:
            for x in U:
                channels[x].add(i)
            for x in E:
                emitters[x].add(i)
    incident = defaultdict(set)
    for x in emitters:
        for p in d["eligible"][x]:
            incident[p].add(x)
    # Inactive tasks have no possible assignment and cannot connect pools.
    parts = []
    while emitters:
        x, leaves_of_part = emitters.popitem()
        tasks, stack = {x}, [x]
        while stack:
            for p in d["eligible"][stack.pop()]:
                for z in incident.pop(p, ()):
                    if z in emitters:
                        tasks.add(z)
                        leaves_of_part.update(emitters.pop(z))
                        stack.append(z)
        parts.append((tasks, leaves_of_part))
    return channels, parts


def _bisect(i, n):
    m = (i + n) // 2
    return i if n == i + 1 else [_bisect(i, m), _bisect(m, n)]


def _single(d, leaves,meter):
    channels, parts = _pins(d, leaves)
    required = set(d.get("must", ()))
    if not required <= channels.keys():
        return {}

    def combine(left, right):
        for (u, f, k, e), (n, w, c) in left.items():
            for (v, g, l, j), (m, z, p) in right.items():
                meter('states')
                if u.isdisjoint(v):
                    yield (u | v, f | g, k | l, e | j), (n * m, w * z, c + p)

    def walk(tree):
        if type(tree) is int:
            I, entries = {tree}, leaves[tree].items()
        else:
            A, L = walk(tree[0])
            B, R = walk(tree[1])
            I, entries = A | B, combine(L, R)
        # First completed subtree containing the support is the LCA.
        done = {x for x, S in channels.items() if S <= I}
        for x in done:
            del channels[x]
        closed = set()
        for j in range(len(parts)-1, -1, -1):
            if parts[j][1] <= I:
                closed.update(parts.pop(j)[0])
        must, checked, table = done & required, {}, {}
        for (u, f, k, e), value in entries:
            if not must <= u:
                continue
            batch = e & closed
            if batch not in checked:
                checked[batch] = _fits(d, batch)
            if checked[batch]:
                _add(table, (u - done, f, k, e - closed), *value)
        return I, table

    return walk(d.get("tree") if d.get("tree") is not None else _bisect(0, len(leaves)))[1]


def _readings(histories, banned, rows):
    for y in histories:
        for b in [None, *banned]:
            mass, price = Q(0), None
            for F, K, x, c in rows:
                if b not in F and y.isdisjoint(K):
                    mass += x
                    price = c if price is None else min(c, price)
            yield (y, b), (mass, price)


def statistics(d, leaves,meter):
    table = _single(d, leaves,meter)
    rows = [(f, k, w, c) for (_, f, k, _), (_, w, c) in table.items()]
    histories = {EMPTY} | {k for f, k, w, c in rows}
    meter.peak('columns',len(histories)*(1+len(d['bans'])))
    return sum(n for n, w, c in table.values()), dict(_readings(histories, d["bans"], rows))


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


def inspect_raw(d, a,meter):
    """Check all raw statistics and, if supplied, one controller and archive."""
    _fields(a, "n plan archive audit")
    leaves = reverse_leaves(d,meter)
    n, ledger = statistics(d, leaves,meter)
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
        return leaves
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
    return leaves
