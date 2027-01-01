# Independent panel C

Run `python -B generate.py` with Python 3.11. The generator uses only the standard library and writes deterministic UTF-8 JSON to `cases.json` beside the script. The 24 entries cover orders 3 through 8. Each order has two feasible and two infeasible problems. Odd IDs use the raw form and even IDs carry explicit requests.

Each candidate plan corresponds to a permutation of the columns. The generator enumerates every permutation and calculates its cost, weight and surviving queries. It retains every price minimizer for each single ban. The null query is checked separately for its mass and minimum.

Every plan has exactly one failure color. The two single bans therefore partition the plans into disjoint, nonempty survivor classes. Any feasible table of at most two rows must select exactly one plan from each class. Each selected plan must minimize price within its class. Assigning it the total weight of the class preserves that query's mass, and the two totals add to the original mass. The cheaper of the selected plans attains the null minimum.

Identical observations prevent service because no plan survives both bans. With distinct observations the surviving row is forced. The generator checks candidate pairs for equality on locked indices and counts the union of task names against the pool capacity. Every feasible pair has the same worst execution cost, the larger of the two class minima. The expected answer is `null` when no pair works, or the length and the exact cost as a reduced rational string.

Price patterns include flat rows, random entries, and matrices with low-cost choices along a cycle or one or two transpositions. Rows other than the failure row and all columns are relabeled using fixed seeds. At orders 7 and 8 the generator checks that each single ban has at most two optimal plans.
