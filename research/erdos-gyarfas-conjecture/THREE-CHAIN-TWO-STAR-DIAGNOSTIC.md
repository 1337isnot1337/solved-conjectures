# A two-star diagnostic for the saturated three-chain case

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Research checkpoint. Direct audit only; no independent review, priority claim, or resolution.

Let $J$ be connected and obtained by deleting three disjoint marked edges $a_i b_i$ from a simple cubic bipartite graph $H$. In the minor indexed by $i,j$ consider the perfect matchings of $`J-\{a_i,b_j\}`$, with cofactor sign (multiply the determinant term by $(-1)^{i+j}$ for fixed initial row and column order). Use an edge $ij$ in the auxiliary bipartite graph on three row ports and three column ports if this matching set is nonempty.

If $J$ has no ordinary 8-cycle and $H$ has no conformal four-divisible cycle avoiding the three marks, then either:
1. some **off-diagonal** minor has matching terms of both signs; or
2. every nonempty minor has constant sign, and the resulting signed support graph has a cycle with negative sign product.

The proof uses no empty-port-grid or connectivity-of-cuts hypothesis beyond connected $J$. In case 1 there is a four-divisible alternating cycle in $J$ whose complement can be matched after deleting the indicated unmatched off-diagonal ports, not necessarily in $H$. In case 2 the obstruction is a square or hexagon in the auxiliary signed support graph (not a physical cycle).

**Proof.** Two opposite-sign terms in a nonempty minor give an alternating cycle of length divisible by four, conformal in the minor graph. For a diagonal minor its complementary matching extends by $a_i b_i$, contradicting the port-free assumption in $H$. Thus any mixed-sign minor is off-diagonal. If none is mixed and every support cycle has positive product, choose a sign at each row and column port to align the minor signs. This is exactly the elementary balance criterion: propagate signs along a spanning forest, and every nontree edge is consistent by its fundamental cycle.

Add a new vertex of each color, joining each by a star to all three ports of the opposite color. This simple connected cubic bipartite graph has perfect matching strata indexed by one edge from each star. Expanding the two star choices gives the corresponding cofactor term up to a common sign (the new row and column can be ordered first). So the assigned signs make the cap Pfaffian. A switch of either entire star changes the common sign only and leaves at most one reversal per star. The [two-vertex avoidance argument for a signed cubic cap](FIVE-SIX-CUT-CONFORMAL.md#3-avoiding-both-new-vertices) now gives an ordinary 8-cycle avoiding both star centers, hence entirely in $J$. This is a contradiction. It remains to rule out the off-diagonal mixed case or the signed support obstruction; they do not imply a conjecture counterexample. The original odd third interaction is not assumed to vanish.
