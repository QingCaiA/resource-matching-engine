"""Finite universal implications between bounds on projection cardinalities.

Only the alphabet sizes and the indicated inequalities are assumed. This is
not a test of feasibility in a particular matching or deployment instance.
All coordinates and witness letters are zero based. No optimizer imports.
"""
from collections import Counter


def _nat(x):
    return type(x) is int and x >= 0


def _inputs(dims, H, rules, target, budget):
    if not (_nat(H) and _nat(budget) and type(dims) in (list, tuple)
            and dims and all(_nat(d) and d > 0 for d in dims)
            and type(rules) in (list, tuple)):
        raise ValueError("positive dimensions, natural height and budget, list of rules")

    def bound(item):
        if type(item) not in (list, tuple) or len(item) != 2:
            raise ValueError("expected [scope, bound]")
        s, k = item
        if not (type(s) in (list, tuple) and s and _nat(k)
                and all(_nat(i) and i < len(dims) for i in s)
                and len(s) == len(set(s))):
            raise ValueError("distinct in-range indices and a natural bound")
        return frozenset(s), k

    return [bound(x) for x in rules], bound(target)


class _Exhausted(Exception):
    pass


class _Work:
    def __init__(self, budget):
        self.spent = self.states = 0
        self.budget = budget

    def debit(self, amount):
        if amount > self.budget - self.spent:
            raise _Exhausted(amount)
        self.spent += amount


def _grow(chain, axes, dims, remaining):
    """Extend a down-set by its greatest graded-lex monomial, once."""
    present = set(chain)
    last = chain[-1]
    for parent in chain:
        if len(parent) + 1 < len(last):
            continue
        for i in axes:
            if parent and i < parent[-1]:
                continue
            if parent.count(i) + 1 >= dims[i]:
                continue
            word = parent + (i,)
            if len(word) == len(last) and word <= last:
                continue
            # Deleting the last letter gives parent. Check all other covers.
            if any(word[:j] + word[j+1:] not in present
                   for j in range(len(parent)) if word[j] != word[j+1]):
                continue
            support = frozenset(word)
            left = [(s, c - int(support <= s)) for s, c in remaining]
            if all(c >= 0 for s, c in left):
                yield chain + (word,), left


def decide(dims, H, rules, target, budget=5000):
    """Return status yes, no (with a concrete witness) or unknown.

    A unit covers preflight after syntax validation. Each expanded down-set
    D reserves |D| times the number of active axes, including skipped pairs.
    Writing a negative witness also reserves one unit per matrix element.
    These combinatorial units do not bound total CPU, bit complexity or RAM.
    """
    old, (scope, b) = _inputs(dims, H, rules, target, budget)
    work = _Work(budget)

    def result(status, reason, **fields):
        return dict(status=status, reason=reason, spent=work.spent,
                    states=work.states, **fields)

    try:
        work.debit(1)
        if H <= b:
            return result("yes", "height")
        if any(c == 0 for _, c in old):
            return result("yes", "empty")
        active = {i for i in scope if dims[i] > 1}
        for s, c in old:
            if c == 1:
                active.difference_update(s)
        axes = sorted(active)
        box = 1
        for i in axes:
            if box > b // dims[i]:
                box = b + 1
                break
            box *= dims[i]
        if box <= b:
            return result("yes", "box")
        if any(active <= s and c <= b for s, c in old):
            return result("yes", "inclusion")
        # Constraints with cap > b cannot reject a (b+1)-row witness.
        remaining = [(s, c - 1) for s, c in old if c <= b and s & active]
        stack = [iter([(((),), remaining)])]
        while stack:
            entry = next(stack[-1], None)
            if entry is None:
                stack.pop()
                continue
            chain, left = entry
            if len(chain) == b + 1:
                work.debit(len(chain) * len(dims))
                witness = []
                for word in chain:
                    counts = Counter(word)
                    witness.append([counts[j] for j in range(len(dims))])
                return result("no", "table", witness=witness)
            work.debit(len(chain) * len(axes))
            work.states += 1
            stack.append(_grow(chain, axes, dims, left))
        return result("yes", "exhausted")
    except _Exhausted as e:
        return result("unknown", "budget", needed_next=e.args[0])


def verify_no(dims, H, rules, target, witness):
    """Read the claimed full table directly. Does not require compression."""
    old, (scope, b) = _inputs(dims, H, rules, target, 0)
    if not (type(witness) is list and len(witness) == b + 1 <= H):
        return False
    if any(type(row) is not list or len(row) != len(dims)
           or any(not _nat(x) or x >= d for x, d in zip(row, dims))
           for row in witness):
        return False

    def cardinal(s):
        return len({tuple(row[j] for j in s) for row in witness})

    return cardinal(scope) > b and all(cardinal(s) <= c for s, c in old)


def _dense_extensions(table, sizes, constraints):
    """Independent traversal in ordinary lexicographic order on vectors."""
    present = set(table)
    for row in table:
        # A nonzero vector has a unique parent via the first positive entry.
        for j, value in enumerate(row):
            if value + 1 < sizes[j]:
                z = row[:j] + (value + 1,) + row[j+1:]
                if z > table[-1] and all(
                    z[:k] + (v - 1,) + z[k+1:] in present
                    for k, v in enumerate(z) if v > 0):
                    enlarged = table + (z,)
                    if all(len({tuple(t[i] for i in indices) for t in enlarged}) <= cap
                           for indices, cap in constraints):
                        yield enlarged
            if value:
                break


def verify_yes(dims, H, rules, target, budget=5000):
    """Prove implication again from source. False includes insufficient work.

    Independent dense traversal uses direct projections, a different order,
    no residual capacities, and neither decide nor its extension routine.
    The reservation for a completed yes is identical for both traversals.
    """
    old, (scope, b) = _inputs(dims, H, rules, target, budget)
    if budget == 0:
        return False
    if b >= H or any(k == 0 for s, k in old):
        return True
    fixed = {j for s, k in old if k == 1 for j in s}
    index = [j for j in sorted(scope - fixed) if dims[j] != 1]
    sizes = tuple(dims[j] for j in index)
    product = 1
    for d in sizes:
        product *= min(d, b + 1)
        if product > b:
            break
    if product <= b:
        return True
    constraints = []
    for s, k in old:
        if k > b:
            continue
        indices = tuple(i for i, j in enumerate(index) if j in s)
        if len(indices) == len(index):
            return True
        if indices:
            constraints.append((indices, k))
    remaining = budget - 1
    stack = [iter([((0,) * len(index),)])]
    while stack:
        table = next(stack[-1], None)
        if table is None:
            stack.pop()
            continue
        if len(table) > b:
            return False
        remaining -= len(table) * len(index)
        if remaining < 0:
            return False
        stack.append(_dense_extensions(table, sizes, constraints))
    return True
