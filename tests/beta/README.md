# Independent panel B

Run `python -B generate.py` with Python 3.11 to rebuild `cases.json`. Only the
standard library is needed. Each odd case uses explicit options. Its even
partner has one isolated source and sink per block, with one parallel arc
per option. This bijection preserves every row attribute and projection.

The first 18 pairs vary observation groups, budgets, channels, shared tasks,
pool eligibility, and projection bounds. Another 12 use a fixed random seed.
The oracle enumerates row choices, task assignments, nonempty tables in order
of size, and all policies on observation classes. It checks all original
minimum prices and uses rational elimination for the shared weight vector.

For a proposed table, the null query fixes the sum of the weights. Thus the
nonnegative solutions on that table form a bounded polytope. Every vertex has
independent positive columns, since a dependence would allow small moves in
both directions. A strictly positive solution exists exactly when the union
of feasible vertex supports covers the table. Necessity follows by convex
decomposition, and averaging the covering vertices proves sufficiency.
The oracle enumerates these supports directly.

Each expected answer is either `null` for infeasibility or a pair giving the
minimum length and then the least worst-case price as an exact string.
