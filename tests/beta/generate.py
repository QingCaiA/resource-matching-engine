"""Construct paired synthetic inputs and compute exact answers independently."""
import json
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random


def fits(d, tasks):
    return any(all(xs.count(p) <= n for p, n in d["pools"].items())
               for xs in product(*(d["eligible"][t] for t in sorted(tasks))))


def basic(cols, totals):
    """Do these independent columns carry a strictly positive solution?"""
    n = len(cols)
    a = [list(map(Fraction, r)) for r in zip(*cols, totals)]
    for i in range(n):
        k = next((k for k in range(i, len(a)) if a[k][i]), None)
        if k is None:
            return False
        a[i], a[k] = a[k], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for j in range(len(a)):
            if i != j and a[j][i]:
                a[j] = [v - a[j][i] * u for v, u in zip(a[j], a[i])]
    return all(a[i][-1] > 0 for i in range(n)) and all(r[-1] == 0 for r in a[n:])


def oracle(d):
    qs = [None, *d["bans"]]
    rows = []
    for g in product(*(b["options"] for b in d["blocks"])):
        channels = [c for o in g for c in o["use"]]
        tasks = set().union(*(o["tasks"] for o in g))
        if len(channels) != len(set(channels)) or not fits(d, tasks):
            continue
        fails = set().union(*(o["fail"] for o in g))
        rows.append((tuple(o["ids"][0] for o in g), tasks,
                     tuple(int(b not in fails) for b in qs),
                     prod(o["weight"] for o in g), sum(o["cost"] for o in g)))
    if not rows:
        return None
    coords, work, cols, weights, price = zip(*rows)
    totals = [sum(w * x for w, x in zip(weights, col)) for col in zip(*cols)]
    indices = range(len(rows))

    def minima(t):
        return [min((price[i] for i in t if cols[i][j]), default=None)
                for j in range(len(qs))]

    original = minima(indices)
    obs = {}
    for k in d["rule"]["initial"]:
        node = d["rule"]["layers"][0][k]
        obs.setdefault(node["obs"], set()).add(qs.index(node["ban"]))
    supports = []
    for n in range(1, min(d["H"], len(rows)) + 1):
        tables = list(combinations(indices, n))
        if n <= len(qs):
            supports.extend(set(t) for t in tables if basic([cols[i] for i in t], totals))
        scores = []
        for t in tables:
            if any(len({tuple(coords[i][j] for j in js) for i in t}) > cap
                   for js, cap in d["limits"]):
                continue
            if not fits(d, set().union(*(work[i] for i in t))) or minima(t) != original:
                continue
            if set().union(*(s for s in supports if s.issubset(t))) != set(t):
                continue
            menus = [[i for i in t if all(cols[i][j] for j in js)] for js in obs.values()]
            for policy in product(*menus):
                score = max(price[i] for i in policy)
                if "B" not in d or score <= d["B"]:
                    scores.append(score)
        if scores:
            return [n, str(Fraction(min(scores)))]
    return None


def opt(fail="", cost=0, weight=1, tasks="", channel=None):
    return dict(fail=list(fail), cost=cost, weight=weight, tasks=list(tasks),
                use=[] if channel is None else [channel])


def make(grid, bans, groups, h, *, caps=(2, 2), flexible=False, limits=(), budget=None):
    blocks = [{"options": [dict(o, ids=[f"b{i}a{j}"]) for j, o in enumerate(g)]}
              for i, g in enumerate(grid)]
    nodes = [dict(obs=f"o{i}", ban=None if b == "-" else b, edges=[{"to": 0}])
             for i, group in enumerate(groups.split()) for b in group]
    used = sorted({t for g in grid for o in g for t in o["tasks"]})
    allowed = {"a": ["p"], "b": ["p", "q"] if flexible else ["p"],
               "c": ["q"], "d": ["p", "q"]}
    data = dict(domain="options", blocks=blocks, bans=list(bans), H=h,
                pools=dict(zip(("p", "q"), caps)), eligible={t: allowed[t] for t in used},
                limits=[[list(js), k] for js, k in limits],
                rule=dict(initial=list(range(len(nodes))), layers=[nodes]))
    if budget is not None:
        data["B"] = budget
    return data


def direct(data):
    out = {k: v for k, v in data.items() if k not in ("domain", "blocks")}
    out["demands"], out["arcs"] = [], []
    for i, block in enumerate(data["blocks"]):
        s, t = f"s{i}", f"t{i}"
        out["demands"].append([s, t])
        for o in block["options"]:
            arc = {k: v for k, v in o.items() if k not in ("ids", "use")}
            arc.update(src=s, dst=t, id=o["ids"][0])
            if o["use"]:
                arc.update(channel=o["use"][0])
            out["arcs"].append(arc)
    return out


def panel():
    corners = [[opt("x"), opt("y"), opt("xy", 3), opt("", 7)]]
    for groups, h, budget in [("- x y", 3, None), ("- xy", 3, None),
                              ("- xy", 4, 7), ("- xy", 4, 6)]:
        yield make(corners, "xy", groups, h, budget=budget)
    for blocked in (False, True):
        pair = [[opt("x", 0, 3), opt("", 4, channel="left")],
                [opt("y", 0, 3), opt("", 8, channel="left" if blocked else "right")]]
        for groups in ("x y", "xy"):
            yield make(pair, "xy", groups, 4)
    load = [[opt("x", 1, tasks="ac"), opt("", 4, tasks="bc")],
            [opt("", 2, tasks="c")]]
    for caps, flex in [((1, 2), False), ((1, 2), True),
                       ((2, 1), False), ((1, 1), True)]:
        yield make(load, "x", "- x", 2, caps=caps, flexible=flex)
    cube = [[opt(b, 1, 5), opt("", j + 3)] for j, b in enumerate("xyz")]
    for groups, h, cap in [("x y z", 4, 2), ("x y z", 4, 3), ("xy z", 5, 3),
                           ("xy z", 5, 4), ("xyz", 4, 4), ("xyz", 5, 4)]:
        yield make(cube, "xyz", groups, h, limits=[((0,), 2), ((0, 1), cap)])
    rng = Random(623019)
    for k in range(12):
        grid = [[opt(rng.choice(["x", "y", "xy", ""]), rng.randrange(6),
                     rng.randint(1, 4), rng.choice(["a", "b", "c", "cd", "d"]),
                     rng.choice(["red", "blue", None])) for _ in range(2)]
                for _ in range(2)]
        grid[0].append(opt("", rng.randint(1, 7), tasks="c"))
        grid[1].append(opt("", rng.randint(1, 7), tasks="d"))
        yield make(grid, "xy", ("- x y", "xy -", "-x y")[k % 3], 4,
                   caps=(1 + k % 2, 2), flexible=k % 3 != 0,
                   limits=[((1,), 2 + k % 2)])


def main():
    cases = []
    for item in panel():
        expected = oracle(item)
        for rep in (item, direct(item)):
            cases.append(dict(id=f"B{len(cases) + 1:02d}", input=rep, expected=expected))
    assert len({json.dumps(c["input"], sort_keys=True) for c in cases}) == len(cases)
    assert 0 < sum(c["expected"] is None for c in cases) < len(cases)
    dest = Path(__file__).with_name("cases.json")
    dest.write_text(json.dumps(cases, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(len(cases), "cases,", sum(c["expected"] is not None for c in cases), "feasible")


if __name__ == "__main__":
    main()
