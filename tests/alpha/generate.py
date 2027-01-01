"""Build panel A and compute its answers using exact finite enumeration."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
from typing import NamedTuple


class Row(NamedTuple):
    cost: Q
    weight: Q
    fail: frozenset
    cool: frozenset


def expand(data):
    for choices in product(*(b["options"] for b in data["blocks"])):
        weight = Q(1)
        for o in choices:
            weight *= Q(o["weight"])
        yield Row(sum(Q(o["cost"]) for o in choices), weight,
                  frozenset().union(*(o["fail"] for o in choices)),
                  frozenset().union(*(o["cool"] for o in choices)))


def basic_solution(columns, target):
    """Return a strictly positive solution on independent columns, if any."""
    n = len(columns)
    matrix = [[Q(x) for x in row] for row in zip(*columns, target)]
    for j in range(n):
        pivot = next((i for i in range(j, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            return False
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        scale = matrix[j][j]
        matrix[j] = [x / scale for x in matrix[j]]
        for i, row in enumerate(matrix):
            if i != j and row[j]:
                matrix[i] = [x - row[j] * y for x, y in zip(row, matrix[j])]
    return (all(row[-1] > 0 for row in matrix[:n])
            and all(row[-1] == 0 for row in matrix[n:]))


def scenarios(rule):
    """Expand the adversary first, before choosing any actions."""
    frontier = [(i, (), (), Q(0)) for i in rule["initial"]]
    for layer in rule["layers"]:
        following = []
        for i, obs, bans, fees in frontier:
            node = layer[i]
            for edge in node["edges"]:
                following.append((edge["to"], obs + (node["obs"],),
                                  bans + (node["ban"],), fees + Q(edge.get("fee", 0))))
        frontier = following
    return [(obs, bans, fees) for _, obs, bans, fees in frontier]


def play(table, paths):
    # A policy is a labeling of the observation-prefix tree. Every edge of
    # this tree requires disjoint cooldown sets at its two endpoints.
    forbidden = {}
    for obs, bans, _ in paths:
        for t, ban in enumerate(bans, 1):
            forbidden.setdefault(obs[:t], set()).add(ban)
    keys = sorted(forbidden, key=lambda k: (len(k), k))
    domains = [[r for r in table if not r.fail & forbidden[k]] for k in keys]
    if any(not d for d in domains):
        return None
    best = None
    policy = {}

    def visit(i):
        nonlocal best
        if i == len(keys):
            price = max(fees + sum(policy[obs[:j]].cost for j in range(1, len(obs)+1))
                        for obs, _, fees in paths)
            best = price if best is None else min(best, price)
            return
        key = keys[i]
        for r in domains[i]:
            if len(key) == 1 or not r.cool & policy[key[:-1]].cool:
                policy[key] = r
                visit(i + 1)

    visit(0)
    return best


def answer(data):
    rows = list(expand(data))
    queries = list(product(dict.fromkeys([frozenset()] + [r.cool for r in rows]),
                           [None] + data["bans"]))
    columns = [tuple(int(not r.cool & prev and ban not in r.fail)
                     for prev, ban in queries) for r in rows]
    target = [sum(r.weight * x for r, x in zip(rows, test)) for test in zip(*columns)]
    minima = []
    for test in zip(*columns):
        passing = [i for i, x in enumerate(test) if x]
        if passing:
            low = min(rows[i].cost for i in passing)
            minima.append({i for i in passing if rows[i].cost == low})
    paths = scenarios(data["rule"])
    bases = []
    for size in range(1, min(len(rows), data["H"]) + 1):
        prices = []
        for group in combinations(range(len(rows)), size):
            chosen = set(group)
            if basic_solution([columns[i] for i in group], target):
                bases.append(chosen)
            # A bounded nonnegative solution polytope has a point positive
            # everywhere exactly when the vertex supports cover every index.
            if chosen != set().union(*(b for b in bases if b <= chosen)):
                continue
            if not all(m & chosen for m in minima):
                continue
            cost = play([rows[i] for i in group], paths)
            if cost is not None and ("B" not in data or cost <= Q(data["B"])):
                prices.append(cost)
        if prices:
            return [size, str(min(prices))]
    return None


def opt(price, mass, fails="", cooldown=""):
    return {"cost": str(price), "weight": str(mass),
            "fail": list(fails), "cool": list(cooldown)}


def node(obs, ban, *destinations):
    return {"obs": obs, "ban": ban,
            "edges": [{"to": i, "fee": str(fee)} for i, fee in destinations]}


def schedule(k):
    a, b = Q(k + 1, 3), Q(9 - k, 4)
    return [
        [node("fog", "f", (0, a), (1, 0)),
         node("mist" if k % 2 else "fog", "g", (1, b), (0, 0))],
        [node("east", "g", (0, b)), node("west", "f", (1, a))],
        [node("dusk", "f", (0, a)), node("dusk", "g", (0, 0))],
    ]


def instance(blocks, bans, limit, layers):
    for i, block in enumerate(blocks):
        for j, option in enumerate(block):
            option["ids"] = [f"b{i}r{j}"]
    return {"domain": "options", "blocks": [{"options": b} for b in blocks],
            "bans": list(bans), "H": limit, "eligible": {}, "pools": {},
            "rule": {"initial": list(range(len(layers[0]))), "layers": layers}}


def examples():
    rng = Random(857319)
    for k in range(8):
        # Two cooldown classes. Extra alternatives can survive both bans.
        block = [opt(1 + int(c == "b"), "5/3", f, c)
                 for c in "ab" for f in "fg"]
        if k >= 2:
            block.append(opt(Q(k + 3, 2), "2/7", "", "a"))
        if k >= 5:
            block.append(opt(Q(k + 2, 3), "7/4", "", "b"))
        yield instance([block], "fg", len(block), schedule(k))

    for k in range(8):
        # The alternating pairs of a four-cycle have the same column sum.
        block = [opt(1 + (j == k % 4 and k >= 4), Q(1 + (j == 0 and k % 3 == 1), 3),
                     pair) for j, pair in enumerate(("fg", "gh", "hi", "if"))]
        layers = schedule(k)
        layers[1][0]["ban"] = "h"
        layers[1][1]["ban"] = "i"
        yield instance([block], "fghi", (2, 3, 4, 3, 4, 2, 3, 4)[k], layers)

    for k in range(8):
        first = [opt("1/7", "3/2", "", "a"),
                 opt(k % 3, "2/3", "h" if k >= 4 else "", "b")]
        second = [opt(0, "5/4", "f"), opt("2/3", 1, "g"),
                  opt(3, "1/9", "", "a" if k in (2, 5) else "")]
        layers = schedule(k)
        if k >= 4:
            layers[1][0]["ban"] = "h"
        yield instance([first, second], "fgh" if k >= 4 else "fg",
                       5 if k in (0, 7) else 6, layers)

    for k in range(8):
        # Intersecting cooldown sets, including an unrestricted fallback.
        block = [opt(Q(1 + k % 2, 3), "1/3", "f", "ab"),
                 opt("1/2", "7/8", "g", "bc"), opt(1, "9/5", "", "c"),
                 opt(2, "8/9", "", "a"), opt(4, "3/8", "fg", "b"),
                 opt(3, "2/5", "" if k % 3 else "f")]
        layers = schedule(k)
        layers[1][0]["obs"] = "west"
        layers[2][0]["ban"] = None
        d = instance([block], "fg", 6, layers)
        if k in (1, 3, 4, 6):
            d["B"] = ("5/2", "11", "6", "21/2")[(1, 3, 4, 6).index(k)]
        yield d

    for k in range(8):
        # Rational samples with repeated static signatures and different costs.
        block = [opt(Q(rng.randrange(9), 5), Q(rng.randrange(1, 9), 7), f, c)
                 for f, c in [("f", "a"), ("g", "b"), ("", "a"), ("", "b"),
                              ("f", "a"), ("g", "b")]]
        block.append(opt("5/4", "4/11", rng.choice(["fg", "f", "g", ""]), ""))
        rng.shuffle(block)
        layers = schedule(k)
        layers[1][0]["edges"].append({"to": 1, "fee": "1/9"})
        if k % 2:
            layers[0][1]["obs"] = "fog"
        yield instance([block], "fg", 4 + k % 4, layers)

    for k in range(8):
        # Two different ambiguous observations can force adjacent cycle
        # columns into the table, even though two opposite columns suffice
        # for the static equations alone.
        block = [opt("1/3", "2/7", pair) for pair in ("fg", "gh", "hi", "if")]
        layers = [
            [node("first", "f", (0, "3/4")), node("first", "g", (1, "5/4"))],
            [node("second", "g", (0, "7/6")),
             node("second" if k < 5 else "third", "h", (0, "1/6"))],
        ]
        d = instance([block], "fghi", (2, 3, 4, 4, 4, 2, 3, 4)[k], layers)
        if k in (3, 4, 6, 7):
            d["B"] = "31/12" if k in (3, 6) else "5/2"
        yield d


def main():
    records = [{"id": f"A{i:02d}", "input": d, "expected": answer(d)}
               for i, d in enumerate(examples(), 1)]
    path = Path(__file__).with_name("cases.json")
    path.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(len(records), "cases,", sum(r["expected"] is None for r in records), "infeasible")


if __name__ == "__main__":
    main()
