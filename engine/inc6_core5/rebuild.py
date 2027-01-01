"""Independent reconstruction of the ordered, padded structural circuit.

The input leaves come from raw_audit.inspect_raw. No proof record or solver
table is used here. A gate is a disjunction. Its alternatives are leaf words
with their own prices, or ordered pairs of smaller gate numbers. Never form a
cross product of child price records.
"""
from collections import defaultdict
from itertools import product

from .raw_audit import _fits


def _support(d, leaves):
    channels = defaultdict(set)
    use = defaultdict(set)
    for i, menu in enumerate(leaves):
        for u, _, _, jobs in menu:
            for name in u:
                channels[name].add(i)
            for t in jobs:
                use[t].add(i)
    for name in d.get("must", ()):
        # An absent mandatory channel fails when the root is formed.
        channels.setdefault(name, set(range(len(leaves))))

    # Partition the active tasks by shared eligible pools. A component is
    # not final until all its possible emitters have been seen.
    parent = {t: t for t in use}

    def root(t):
        while parent[t] != t:
            parent[t] = parent[parent[t]]
            t = parent[t]
        return t

    first = {}
    for t in use:
        for pool in d["eligible"][t]:
            parent[root(t)] = root(first.setdefault(pool, t))
    scope = defaultdict(set)
    for t, emitters in use.items():
        scope[root(t)].update(emitters)
    return channels, {t: scope[root(t)] for t in use}


def _compatible(left, right):
    """Yield all nonconflicting pairs of slots, before any other parent test."""
    occupied = defaultdict(int)
    for i, (slots, *_) in enumerate(right):
        bit = 1 << i
        for j, (u, _, _) in enumerate(slots):
            for x in u:
                occupied[j, x] |= bit
    full = (1 << len(right)) - 1
    for item in left:
        valid = full
        for j, (u, _, _) in enumerate(item[0]):
            for x in u:
                valid &= ~occupied.get((j, x), 0)
        while valid:
            bit = valid & -valid
            yield item, right[bit.bit_length() - 1]
            valid ^= bit


def _token(k):
    return tuple(tuple(sorted(s)) for s in k)


def _order(key):
    rows, tasks, classes = key
    return tuple(map(_token, rows)), tuple(sorted(tasks)), classes


def _partition(seq):
    return tuple(seq.index(x) for x in seq)


def rebuild(d, L, tree, h, tick):
    """Reconstruct all gates and the mapping from root IDs to ordered slots.

    Called only after the input grammar, exact arity, tree and leaves have
    been checked. Charge each leaf trial and each channel-compatible join,
    including candidates rejected by forced names, caps or seat feasibility.
    """
    if h == 0:
        return [], {}
    channels, duties = _support(d, L)
    limits = d.get("limits", ())
    groups = {i: set(S) for i, (S, b) in enumerate(limits) if b < d["H"]}
    gates = []
    flat = (0,) * h

    def visit(t):
        leaf = type(t) is int
        if leaf:
            a = b = set()
            region = {t}
        else:
            a, left = visit(t[0])
            b, right = visit(t[1])
            region = a | b

        def crosses(S):
            return bool(S & region and S - region)

        def closes(S):
            return S <= region and not (S <= a or S <= b)

        U = {x for x, S in channels.items() if crosses(S)}
        E = {x for x, S in duties.items() if crosses(S)}
        must = {x for x in d.get("must", ()) if closes(channels[x])}
        active = [i for i, S in groups.items() if crosses(S)]
        tests = {i: limits[i][1] for i, S in groups.items() if closes(S)}
        needed = active + list(tests)
        seats = {frozenset(): True}
        sources = defaultdict(list)

        def add(slots, tasks, parts, branch):
            if must and any(not must <= row[0] for row in slots):
                return
            if any(len(set(parts[i])) > limits[i][1] for i in needed):
                return
            done = tasks - E
            if done not in seats:
                seats[done] = _fits(d, done)
            if not seats[done]:
                return
            labels = tuple((u & U, f, k) for u, f, k in slots)
            key = labels, tasks & E, tuple(parts[i] for i in active)
            sources[key].append(branch)

        if leaf:
            alphabet = sorted(L[t], key=_token)
            chars = range(len(alphabet))
            room = min([h]+[limits[i][1] for i in needed])
            # Independent enumeration by restricted growth strings and injective labels.
            def restricted(prefix,n):
                if len(prefix)==h:
                    from itertools import permutations
                    for lab in permutations(chars,n):
                        yield tuple(lab[i] for i in prefix)
                else:
                    for z in range(min(n+1,room,len(chars))):
                        yield from restricted(prefix+(z,),max(n,z+1))
            words = restricted((),0) if room<h else product(chars, repeat=h)
            for word in words:
                tick("joins")
                keys = [alphabet[i] for i in word]
                eq = _partition(word)
                add([k[:3] for k in keys], frozenset().union(*(k[3] for k in keys)),
                    dict.fromkeys(needed, eq), ("L", t, word, tuple(L[t][k][2] for k in keys)))
        else:
            for (A, X, F, i), (B, Y, G, j) in _compatible(left, right):
                tick("joins")
                slots = [(p | q, x | y, z | w) for (p, x, z), (q, y, w) in zip(A, B)]
                rel = {k: _partition(tuple(zip(F.get(k, flat), G.get(k, flat)))) for k in needed}
                add(slots, X | Y, rel, ("P", i, j))

        entries = []
        for key in sorted(sources, key=_order):
            slots, jobs, cls = key
            entries.append((slots, jobs, dict(zip(active, cls)), len(gates)))
            gates.append(sorted(sources[key]))
        return region, entries

    _, final = visit(tree)
    return gates, {i: slots for slots, _, _, i in final}
