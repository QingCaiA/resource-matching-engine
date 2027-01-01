"""Point audit for verified paths contracts, independent of all solver modules.

Public entry points: HistoryIndex(d,a), verify_query(d,a,y,ban,result).
Neither validates the dynamic policy or certifies optimality. Parse/validate the
input using the engine's paths contract first. This module replays raw paths,
checks deployment, and verifies only the selected ledger column.

The menu is an unambiguous sum/product circuit. Within one request, sum over
incoming arcs at fixed (vertex, visited in current SCC, channels, tasks). At a
cut, retain only crossing channels and tasks in crossing pool components.
Count a task set once when matchable. Distinct arc strings cannot share a
derivation at a sum, and a product uniquely splits into its child strings.
An accepting derivation therefore represents exactly one original row.

For today's row just zero the disallowed arcs. For exact yesterday Y let C(v)
be all possible cool names of the gate and O(v) the union of names outside v
over root contexts. Pass O unchanged through sums, add the sibling C through
products, union at shared children. Reject names outside Y and demand every
name in Y & (C(v)-O(v)) at v. The retained masks differ only on Y&C(v)&O(v).
Neither filter loses a completion. Verify equality again at the root. This
gives at most 2**w entries per gate and 4**w pairs per binary product for
w=max popcount(Y&C&O). Today and unrestricted restoration need no mask.
Counts of alternatives and products let us unrank without listing histories.
The deterministic order follows circuit construction and filter partitions,
not lexicographic order. All positions are zero based. Query work caps charge
arithmetic transitions, not bit operations, memory, or elapsed time.
"""
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
import json
import re


class HistoryLimit(RuntimeError):
    """Resource bound only, never an infeasibility result."""


def _check(ok, msg):
    if not ok:
        raise ValueError(msg)


def _number(x):
    _check(type(x) is int or
           type(x) is str and re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", x), "inexact number")
    return Q(x)


def _set(xs):
    _check(type(xs) in (list, tuple) and all(type(x) is str and x for x in xs)
           and len(xs) == len(set(xs)), "distinct names")
    return frozenset(xs)


def _encoding(z):
    return json.dumps(z, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def _reachable(a, adj):
    found, todo = {a}, [a]
    for v in todo:
        for u in adj[v]:
            if u not in found:
                todo.append(u)
                found.add(u)
    return found


def _deploy(d, tasks):
    # Breadth-first alternating paths, without a loop over numeric capacities.
    used = defaultdict(set)
    assignment = {}
    for x in sorted(tasks):
        todo, prev = [x], {}
        for t in todo:
            for p in d["eligible"][t]:
                if p in prev:
                    continue
                prev[p] = t
                if len(used[p]) < d["pools"][p]:
                    while True:
                        t = prev[p]
                        used[p].add(t)
                        old = assignment.get(t)
                        assignment[t] = p
                        if old is None:
                            break
                        used[old].remove(t)
                        p = old
                    break
                todo.extend(sorted(used[p]))
            else:
                continue
            break
        else:
            return None
    return assignment


def _balanced(indices):
    k = len(indices) // 2
    return [_balanced(indices[:k]), _balanced(indices[k:])] if k else indices[0]


_EMPTY = frozenset()


class _Circuit:
    def __init__(self, d, work):
        self.d = d
        self.work = work
        self.ops = 0
        self.nodes, self.inside = [], []
        self.cool_bits = {x: 1 << i for i, x in enumerate(sorted(
            {x for e in d["arcs"] for x in e.get("cool", [])}))}
        self.impossible = self.gate("sum", ())
        self.one = self.gate("one", ())
        leaves = [self.paths(i, s, t) for i, (s, t) in enumerate(d["demands"])]
        self.scopes(leaves)
        n = len(leaves)
        tree = d.get("tree")
        if tree is None:
            tree = _balanced(list(range(n)))
        self.slots = {_EMPTY: True}
        _, root = self.cut(tree, leaves)
        self.root = root.get((_EMPTY, _EMPTY), self.impossible)
        self.outside = {self.root: 0}
        for j in range(self.root, -1, -1):
            if j not in self.outside:
                continue
            kind, children = self.nodes[j]
            if kind in ("sum", "prod"):
                for k, child in enumerate(children):
                    extra = self.inside[children[1-k]] if kind == "prod" else 0
                    self.outside[child] = self.outside.get(child, 0) | self.outside[j] | extra
        self.live = sorted(self.outside)

    def tick(self):
        self.ops += 1
        if self.ops > self.work:
            raise HistoryLimit("compilation work")

    def bits(self, names):
        return sum(self.cool_bits[x] for x in names)

    def gate(self, kind, children):
        self.tick()
        if kind == "sum" and len(children) == 1:
            return children[0]
        mask = 0
        if kind == "arc":
            mask = self.bits(children[1].get("cool", []))
        else:
            for j in children:
                mask |= self.inside[j]
        self.nodes.append((kind, children))
        self.inside.append(mask)
        return len(self.nodes)-1

    def paths(self, i, s, t):
        adj, rev = defaultdict(set), defaultdict(set)
        out = defaultdict(list)
        for e in self.d["arcs"]:
            a, b = e["src"], e["dst"]
            if a != t and b != s:
                adj[a].add(b)
                rev[b].add(a)
                out[a].append(e)
        corridor = _reachable(s, adj) & _reachable(t, rev)
        if not corridor:
            return {}
        scc = {}
        for v in sorted(corridor):
            if v not in scc:
                block = _reachable(v, adj) & _reachable(v, rev)
                for u in block:
                    scc[u] = block
        # Length layers produce an acyclic circuit even inside an SCC.
        states = {(s, frozenset([s]), _EMPTY, _EMPTY): [self.one]}
        end = defaultdict(list)
        arcs = {}
        for _ in range(len(corridor)):
            step = defaultdict(list)
            for (v, seen, u, tasks), ids in states.items():
                prefix = self.gate("sum", tuple(ids))
                if v == t:
                    end[u, tasks].append(prefix)
                    continue
                for e in out[v]:
                    self.tick()
                    z = e["dst"]
                    c = e.get("channel")
                    if z not in corridor or z in seen or c in u:
                        continue
                    if e["id"] not in arcs:
                        arcs[e["id"]] = self.gate("arc", (i, e))
                    key = (z, (seen & scc[z]) | {z},
                           u if c is None else u | {c}, tasks.union(e.get("tasks", [])))
                    step[key].append(self.gate("prod", (prefix, arcs[e["id"]])))
            states = step
            if not states:
                break
        return {k: self.gate("sum", tuple(g)) for k, g in end.items()}

    def scopes(self, leaves):
        channels, jobs = defaultdict(set), defaultdict(set)
        for i, row in enumerate(leaves):
            for u, tasks in row:
                for c in u:
                    channels[c].add(i)
                for t in tasks:
                    jobs[t].add(i)
        for c in self.d.get("must", []):
            channels.setdefault(c, set(range(len(leaves))))
        # Every component closes as a whole so it never competes with a
        # separately matched group for a pool.
        graph = defaultdict(set)
        for t in jobs:
            for p in self.d["eligible"][t]:
                graph[0, t].add((1, p))
                graph[1, p].add((0, t))
        self.channels, self.jobs = channels, {}
        for t in jobs:
            if t not in self.jobs:
                block = [x for tag, x in _reachable((0, t), graph) if tag == 0]
                scope = set().union(*(jobs[x] for x in block))
                for x in block:
                    self.jobs[x] = scope

    def cut(self, node, leaves):
        if type(node) is int:
            cover = {node}
            parts = []
            terms = leaves[node].items()
        else:
            (a, A), (b, B) = [self.cut(k, leaves) for k in node]
            parts, cover = [a, b], a | b
            def join():
                for ((u, e), l), ((v, f), r) in product(A.items(), B.items()):
                    self.tick()
                    if not (u & v):
                        yield (u | v, e | f), self.gate("prod", (l, r))
            terms = join()
        must = {c for c in self.d.get("must", []) if self.channels[c] <= cover
                and not any(self.channels[c] <= p for p in parts)}
        grouped = defaultdict(list)
        for (u, e), j in terms:
            if not must <= u:
                continue
            closed = frozenset(t for t in e if self.jobs[t] <= cover)
            if closed not in self.slots:
                self.slots[closed] = _deploy(self.d, closed) is not None
            if self.slots[closed]:
                grouped[frozenset(c for c in u if self.channels[c] - cover), e-closed].append(j)
        return cover, {k: self.gate("sum", tuple(g)) for k, g in grouped.items()}


class _Entry:
    __slots__ = ("n", "mass", "cost", "ways", "branches")
    def __init__(self):
        self.n, self.mass, self.cost, self.ways = 0, Q(0), None, 0
        self.branches = []

    def append(self, n, m, c, ways, children):
        self.n += n
        self.mass += m
        if self.cost is None or c < self.cost:
            self.cost, self.ways = c, ways
        elif c == self.cost:
            self.ways += ways
        self.branches.append((n, c, children))


class _Evaluation:
    def __init__(self, g, exact=None, avoid=0, ban=None):
        self.g, self.ops, self.width, self.entries = g, 0, 0, 0
        values = self.values = {}
        for j in g.live:
            kind, spec = g.nodes[j]
            tab = values[j] = {}
            required = 0 if exact is None else exact & g.inside[j] & ~g.outside[j]
            if exact is not None:
                self.width = max(self.width, (exact & g.inside[j] & g.outside[j]).bit_count())
            def emit(mask, n, mass, cost, ways, children):
                if required & ~mask:
                    return
                if mask not in tab:
                    tab[mask] = _Entry()
                tab[mask].append(n, mass, cost, ways, children)
            if kind == "arc":
                self.tick()
                i, e = spec
                if ban in e.get("fail", []) or g.inside[j] & avoid:
                    continue
                if exact is not None and g.inside[j] & ~exact:
                    continue
                emit(0 if exact is None else g.inside[j], 1, _number(e["weight"]),
                     _number(e["cost"]), 1, ())
            elif kind == "one":
                emit(0, 1, Q(1), Q(0), 1, ())
            elif kind == "sum":
                for k in spec:
                    for m, x in values[k].items():
                        self.tick()
                        emit(m, x.n, x.mass, x.cost, x.ways, ((k, m),))
            else:
                a, b = spec
                for (m, x), (n, y) in product(values[a].items(), values[b].items()):
                    self.tick()
                    emit(m | n, x.n*y.n, x.mass*y.mass, x.cost+y.cost, x.ways*y.ways,
                         ((a, m), (b, n)))
            self.entries += len(tab)
        self.key = (g.root, exact or 0)
        self.root = values[g.root].get(self.key[1], _Entry())

    def tick(self):
        self.ops += 1
        if self.ops > self.g.work:
            raise HistoryLimit("one circuit evaluation")

    def restore(self, rank=0, cheapest=False):
        _check(type(rank) is int and 0 <= rank < self.root.n, "original rank")
        ids = [[] for _ in self.g.d["demands"]]
        stack = [(self.key, rank)]
        while stack:
            (j, mask), r = stack.pop()
            kind, data = self.g.nodes[j]
            if kind == "arc":
                ids[data[0]].append(data[1]["id"])
                continue
            z = self.values[j][mask]
            for count, c, children in z.branches:
                if cheapest:
                    if c != z.cost:
                        continue
                elif r >= count:
                    r -= count
                    continue
                if len(children) == 2:
                    a, b = children
                    i, k = divmod(r, self.values[b[0]][b[1]].n)
                    stack.extend([(b, k), (a, i)])
                elif children:
                    stack.append((children[0], r))
                break
        return ids


class HistoryIndex:
    """Original ledger and restoration. A None answer requests original-only mode."""
    def __init__(self, d, a=None, work=4_000_000):
        _check(type(work) is int and work > 0, "work bound")
        _check(d["domain"] == "paths" and len(d["demands"]) > 0, "paths required")
        self.d = d = deepcopy({k: v for k, v in d.items() if k not in ("B", "rule")})
        self.arcs = {e["id"]: e for e in d["arcs"]}
        _check(len(self.arcs) == len(d["arcs"]), "duplicate arc")
        self.assignment, self.archive, self.rows, self.ledger = {}, [], [], None
        self.plan_present = False
        if a is not None:
            self.bind(a)
        self.g = g = _Circuit(d, work)
        self.full = _Evaluation(g)
        self.n = self.full.root.n
        if a is not None:
            _check(type(a["n"]) is int and a["n"] == self.n, "original count")
        self.metrics = dict(compile_ops=g.ops, gates=len(g.nodes), live=len(g.live),
                            initial_ops=self.full.ops, initial_entries=self.full.entries,
                            max_width=0, max_entries=0, evaluations=0, query_ops=0)

    def _read(self, ids):
        d = self.d
        _check(type(ids) is list and len(ids) == len(d["demands"]), "request tuple")
        u, f, k, t = set(), set(), set(), set()
        c, w = Q(0), Q(1)
        for (s, dest), path in zip(d["demands"], ids):
            _check(type(path) is list, "arc sequence")
            seen = {s}
            for name in path:
                _check(type(name) is str and name in self.arcs, "unknown arc")
                e = self.arcs[name]
                _check(e["src"] == s and e["dst"] not in seen, "not a simple path")
                s = e["dst"]
                seen.add(s)
                label = e.get("channel")
                if label is not None:
                    _check(label not in u, "channel conflict")
                    u.add(label)
                f.update(e.get("fail", []))
                k.update(e.get("cool", []))
                t.update(e.get("tasks", []))
                c += _number(e["cost"])
                w *= _number(e["weight"])
            _check(s == dest, "wrong destination")
        _check(set(d.get("must", [])) <= u, "missing must")
        seat = _deploy(d, t)
        _check(seat is not None, "unseat-able original")
        return dict(ids=deepcopy(ids), fail=sorted(f), cool=sorted(k), tasks=sorted(t),
                    cost=str(c), weight=str(w), assignment=seat)

    def bind(self, a):
        d = self.d
        if "audit" in a:
            audit = a["audit"]
            if type(audit) is dict:
                _check(_encoding(audit) == _encoding({"format": "HORIZON/index-1", "static": d}),
                       "index payload")
            else:
                _check(type(audit) is list, "ledger format")
                self.ledger = deepcopy(audit)
        plan = a["plan"]
        self.archive = deepcopy(a["archive"])
        _check(type(self.archive) is list, "archive format")
        if plan is None:
            _check(not self.archive, "negative archive")
            return
        self.plan_present = True
        h = len(self.archive)
        _check(plan["bans"] == d["bans"] and 0 < h <= d["H"] and
               type(plan["rows"]) is list and len(plan["rows"]) == h, "table shape")
        jobs = set()
        for ids, row in zip(self.archive, plan["rows"]):
            raw = self._read(ids)
            for field in ("fail", "cool", "tasks"):
                _check(_set(row[field]) == set(raw[field]), "wrong "+field)
            _check(_number(row["cost"]) == Q(raw["cost"]), "wrong row cost")
            _check(_number(row["x"]) > 0, "nonpositive x")
            self.rows.append((set(raw["fail"]), set(raw["cool"]), Q(raw["cost"]), _number(row["x"])))
            jobs.update(raw["tasks"])
        originals = set(tuple(map(tuple, ids)) for ids in self.archive)
        _check(len(originals) == h, "duplicate row")
        for scope, bound in d.get("limits", []):
            _check(len({tuple(r[i] for i in scope) for r in originals}) <= bound, "projection limit")
        a0 = self.assignment = deepcopy(plan["assignment"])
        _check(type(a0) is dict and set(a0) == jobs, "shared deployment domain")
        _check(all(p in d["eligible"][t] for t, p in a0.items()), "ineligible shared seat")
        _check(all(n <= d["pools"][p] for p, n in Counter(a0.values()).items()), "shared capacity")

    def recover(self, j):
        _check(type(j) is int and 0 <= j < len(self.archive), "stored rank")
        return deepcopy(self.archive[j])

    def restore(self, rank):
        """All original rows, including deleted ones, in circuit order."""
        return self.full.restore(rank)

    def _evaluate(self, **kw):
        z = _Evaluation(self.g, **kw)
        m = self.metrics
        m["evaluations"] += 1
        m["query_ops"] += z.ops
        m["max_width"] = max(m["max_width"], z.width)
        m["max_entries"] = max(m["max_entries"], z.entries)
        return z

    def _column(self, y, ban, source, count, rank):
        _check(ban is None or ban in self.d["bans"], "unknown ban")
        if source is not None:
            _check(set(source["cool"]) == y, "source mismatch")
        z = self._evaluate(avoid=self.g.bits(y), ban=ban) if y or ban is not None else self.full
        root = z.root
        original = self._read(z.restore(cheapest=True)) if root.n else None
        cost = None if root.cost is None else str(root.cost)
        if original is not None:
            _check(ban not in original["fail"] and not y.intersection(original["cool"])
                   and original["cost"] == cost, "original witness")
        mass = str(root.mass)
        if self.ledger is not None:
            cols = [c for c in self.ledger if _set(c["y"]) == y and c["ban"] == ban]
            _check(len(cols) == 1 and cols[0]["mass"] == mass and cols[0]["cost"] == cost,
                   "ledger column")
        winner = stored = None
        if self.plan_present:
            terms = [(c, i, w) for i, (f, k, c, w) in enumerate(self.rows) if ban not in f and not k & y]
            _check(sum((w for _, _, w in terms), Q(0)) == root.mass, "column weight")
            _check(min((c for c, _, _ in terms), default=None) == root.cost, "column cost")
            if terms:
                winner = min(terms)[1]
                stored = self.recover(winner)
        return dict(y=sorted(y), ban=ban, source=source, source_count=count, source_rank=rank,
                    count=root.n, mass=mass, cost=cost, min_count=root.ways, original=original,
                    winner=winner, stored=stored, assignment=deepcopy(self.assignment))

    def query(self, y=(), ban=None, *, rank=None):
        """Empty y with no rank means opening. Pass rank=0 for a real empty-cool row."""
        y = _set(y)
        _check(y <= self.g.cool_bits.keys(), "unknown cool")
        source = count = None
        if y or rank is not None:
            z = self._evaluate(exact=self.g.bits(y))
            count = z.root.n
            _check(count > 0, "no such original yesterday")
            rank = 0 if rank is None else rank
            source = self._read(z.restore(rank))
        return self._column(y, ban, source, count, rank)

    def from_ids(self, ids, ban=None):
        """Known raw yesterday needs no exact-image DP or index of all histories."""
        source = self._read(ids)
        return self._column(frozenset(source["cool"]), ban, source, None, None)

    def lookup(self, y=(), ban=None):
        if type(y) in (set, frozenset):
            y = sorted(y)
        z = self.query(y, ban)
        return z["mass"], z["cost"], None if z["original"] is None else z["original"]["ids"]


def verify_query(d, a, y, ban, result, *, rank=None, ids=None, work=4_000_000):
    """Recheck from raw input, without a trusted cache or saved answers."""
    idx = HistoryIndex(d, a, work)
    if ids is None:
        expected = idx.query(y, ban, rank=rank)
    else:
        _check(rank is None and _set(y) == set(idx._read(ids)["cool"]), "bound source")
        expected = idx.from_ids(ids, ban)
    _check(_encoding(expected) == _encoding(result), "point receipt")
    return True
