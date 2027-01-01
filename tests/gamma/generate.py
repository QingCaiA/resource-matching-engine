"""Build an independent, deterministic panel using only the standard library."""

from fractions import Fraction
from itertools import permutations, product
import json
from math import prod
from pathlib import Path
from random import Random


# order, price pattern, failure colors in logical column order, extra slots,
# logical locked rows, whether the observations coincide
SPECS = [
    (3, "flat",    "abb",      2, (2,),    False),
    (3, "cycle",   "baa",      2, (),      False),
    (3, "noisy",   "aba",      3, (),      False),
    (3, "swap",    "bab",      3, (),      True),
    (4, "cycle",   "abba",     4, (),      False),
    (4, "swap",    "baba",     4, (1,),    False),
    (4, "diamond", "abbb",     2, (1,3),   False),
    (4, "noisy",   "baaa",     4, (0,),    False),
    (5, "noisy",   "bbaba",    5, (),      False),
    (5, "flat",    "aabba",    1, (),      False),
    (5, "swap",    "abbab",    2, (2,3,4), False),
    (5, "diamond", "babaa",    5, (1,2),   False),
    (6, "cycle",   "baabbb",   5, (),      False),
    (6, "diamond", "abbaab",   2, (2,5),   False),
    (6, "noisy",   "bbabba",   7, (),      True),
    (6, "flat",    "abaaaa",   2, (2,3,4), False),
    (7, "swap",    "babbbba",  0, (),      False),
    (7, "wide",    "ababaab",  7, (),      False),
    (7, "diamond", "baabaaa",  2, (1,4),   False),
    (7, "cycle",   "abbabbb",  7, (4,),    False),
    (8, "cycle",   "baaaaaaa", 8, (),      False),
    (8, "wide",    "aabbabab", 8, (),      True),
    (8, "swap",    "abbbbbba", 2, (3,5,7), False),
    (8, "diamond", "baababba", 8, (1,2,7), False),
]


def make_problem(k, spec):
    n, style, tags, extra, locked, hidden = spec
    rng = Random(800081 + k)
    rows = [0] + rng.sample(range(1, n), n - 1)
    cols = rng.sample(range(n), n)
    base = [rng.randrange(6) for _ in range(n)]
    if k in {1, 7, 14, 18}:
        base = [0] * n
    penalty = rng.randrange(1, 15)
    if k in {7, 16, 19, 23}:
        penalty = 0
    arcs = []
    for i in range(n):
        for j in range(n):
            if style == "flat":
                cost = base[i]
            elif style == "wide":
                cost = rng.randrange(1_000_000)
            elif style == "noisy":
                cost = rng.randrange(5)
            else:
                allowed = i == j
                if style == "cycle":
                    allowed |= j == (i + 1) % n
                else:
                    width = 2 if style == "diamond" else 1
                    allowed |= (i == 0 and j <= width) or (j == 0 and i <= width)
                cost = base[i] + (penalty if i == 0 and j else 0)
                if not allowed:
                    cost += 40 + rng.randrange(20)
            r, c = rows[i], cols[j]
            arcs.append({
                "src": f"s{r}", "dst": f"t{r}", "channel": f"c{c}",
                "id": f"e{r}{c}", "cost": cost, "weight": rng.randint(1, 17),
                "tasks": [f"task{r}{c}"], "fail": [tags[j]] if r == 0 else [],
            })
    rng.shuffle(arcs)
    return {
        "demands": [[f"s{i}", f"t{i}"] for i in range(n)],
        "arcs": arcs, "H": 2, "pools": {"P": n + extra},
        "eligible": {a["tasks"][0]: ["P"] for a in arcs},
        "limits": [[[rows[i]], 1] for i in locked], "bans": ["a", "b"],
        "rule": {"initial": [0, 1], "layers": [[
            {"obs": "x", "ban": "a", "edges": [{"to": 0}]},
            {"obs": "x" if hidden else "y", "ban": "b", "edges": [{"to": 0}]},
        ]]},
    }


def solve(d):
    n = len(d["demands"])
    cells = {(a["src"], a["dst"], a["channel"]): a for a in d["arcs"]}
    grid = [[cells[src, dst, f"c{j}"] for j in range(n)] for src, dst in d["demands"]]
    assert len(cells) == n*n == len(d["eligible"]) == len(d["arcs"])
    assert all(not a["fail"] for row in grid[1:] for a in row)
    events = [None, *d["bans"]]
    mass = dict.fromkeys(events, 0)
    best = dict.fromkeys(events)
    optima = {b: [] for b in d["bans"]}
    for p in permutations(range(n)):
        chosen = [grid[i][j] for i, j in enumerate(p)]
        price = sum(a["cost"] for a in chosen)
        weight = prod(a["weight"] for a in chosen)
        for b in events:
            if b in chosen[0]["fail"]:
                continue
            mass[b] += weight
            if best[b] is None or price < best[b]:
                best[b] = price
                if b is not None:
                    optima[b].clear()
            if b is not None and price == best[b]:
                optima[b].append(p)
    assert mass["a"] > 0 and mass["b"] > 0
    assert mass[None] == mass["a"] + mass["b"]
    assert best[None] == min(best["a"], best["b"])
    if n >= 7:
        assert max(map(len, optima.values())) <= 2
    day = d["rule"]["layers"][0]
    if day[0]["obs"] == day[1]["obs"]:
        return None
    for p, q in product(optima["a"], optima["b"]):
        if any(p[i] != q[i] for [i], bound in d["limits"] if bound == 1):
            continue
        tasks = {grid[i][j]["tasks"][0] for perm in (p, q)
                 for i, j in enumerate(perm)}
        if len(tasks) <= d["pools"]["P"]:
            return [2, str(Fraction(max(best["a"], best["b"])))]
    return None


def main():
    cases = []
    matrices = set()
    for k, spec in enumerate(SPECS, 1):
        d = make_problem(k, spec)
        matrices.add(tuple(a["cost"] for a in sorted(d["arcs"], key=lambda a: a["id"])))
        data = d if k % 2 else {"problem": d, "request": {
            "queries": [{"y": [], "ban": b} for b in (None, "a", "b")],
            "recover": "all", "ledger": "full",
        }}
        cases.append({"id": f"C{k:02d}", "input": data, "expected": solve(d)})
    assert len(matrices) == len(cases) == 24
    for n in range(3, 9):
        group = [c for c, spec in zip(cases, SPECS) if spec[0] == n]
        assert len(group) == 4 and sum(c["expected"] is None for c in group) == 2
    output = Path(__file__).with_name("cases.json")
    output.write_text(json.dumps(cases, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
