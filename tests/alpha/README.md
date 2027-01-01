# Panel A

Run `python generate.py` with Python 3.11 to recreate `cases.json` using only
the standard library. The 48 cases include 36 feasible and 12 infeasible
instances. The six groups cover ambiguous observations, dependent columns
on a cycle, Cartesian products, overlapping cooldowns, repeated signatures,
and policies that force extra rows. Some budgets are exactly tight.

The oracle enumerates subsets in order of increasing size. Each static
query contributes one equation and, if nonempty, a set of minimum-price
rows that the subset must meet. The unrestricted query fixes total mass,
so the nonnegative solution polytope is bounded. Its vertices have linearly
independent positive supports, since a dependence allows a small perturbation
in both directions. Exact elimination finds all such supports. A strictly
positive solution exists precisely when their union covers the subset,
by averaging the vertices and using their convex hull.

The oracle expands all adversary paths, enumerates assignments of rows to
observation histories, and checks cooldowns along the history tree. It
takes the maximum total fee over complete paths for each assignment and
minimizes that maximum at the first feasible size. All arithmetic uses
exact fractions. The oracle is intended for small finite fixtures only.
