# Audit of the six-color result

**Scope.** The asserted exact value concerns all orders at least 372 at chromatic number at least six. The all-order algorithm is uniform but can be extremely large in the color parameter. The full sequence of numerical thresholds for unrestricted color parameters is not being claimed as a new solved conjecture. [The source audit](PRIOR.md) separates earlier ingredients.

**Review status.** This is a self-audit under the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). There has been no independent mathematical review, peer review or Lean verification.

## Checks on the arguments

- The degree-sum estimate uses open neighborhoods of adjacent vertices, which are disjoint in a triangle-free graph. The exchange inequalities require the partition to minimize the deletion size. The matching proof only needs to realize each independent neighborhood separately in the matched part.
- The twin replacement uses a second minimization after maximizing the number of edges and minimizing the deletion size. The list includes all smaller-order exceptions with a separate convention for empty graph classes. An arbitrary displayed deletion of a record need not be minimum. Both the asymptotic bound and the six-color argument use a minimum deletion of an actual maximizer.
- The order-12 enumeration was cross-checked with a separate generation by nauty `geng -t` and a three-color search on graph6 records. Among 105,071 triangle-free isomorphism classes at order 11 and 1,262,180 at order 12 the numbers needing at least four colors were 1 and 24. The [published reduction](SIX.md) uses a different generation by odd cycles and neighborhoods. Its counts include repetitions.
- The improving example was first found by searching families of neighborhoods. Several weaker examples were superseded. A SAT check and the self-contained [backtracking check](construction.py) both excluded a five-coloring of the final graph. The latter exhausts 468,300 states, checks triangle-freeness and finds a six-coloring.
- The bound on the correction uses **necessary** conditions for six colors. Replacement of types through $`z`$ only upper-bounds the objective. It need not preserve chromatic number, since the only remaining colorability test depends on the untouched types avoiding $`z`$. Singleton clauses avoiding $`z`$ stay mandatory. The test uses the full graph $`H`$ when shadows deleted with the neighborhood of $`z`$ are restored.
- At a search node the unused-price calculation is a lower bound, since all future cost increments are nonnegative. A claimed coloring is obtained by actually painting the selected vertices. A failed greedy choice never excludes a branch. All comparison masks are checked for independence. The default traversal reduces only the fully symmetric pair by pentagon symmetries. The second replay omits that optimization. Both passed on the homelab using GCC with C++20 and standard library assertions. The first deletion graph took 4,504,771 nodes with the orbit reduction and 29,789,782 without it. The two remaining cases took 1,535 and 1 nodes in each run.

## Checks on the implementation

The [replay commands](CONSTANT.md#6-replay) use the Python standard library and C++20. Run `python3 verify.py` here for the additional small-order checks. The preparatory search used different vertex labels, an explicit check of constraints on the smaller remaining graph, more palette clauses, and two-color component merging for shared colors. The final program uses no precomputed graph files and no minimum-order bound for five colors.

For equality in the vertex-deletion theorem, the two gaps from the unrounded extremal value are at least 5/4, so discarding a fractional part cannot close either gap. Equality in each missing-edge count is forced separately because all slack terms are nonnegative. The case of one size parameter equaling the deletion number includes the case when both do.

The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1344) records publication checks separately from the mathematical computation.
