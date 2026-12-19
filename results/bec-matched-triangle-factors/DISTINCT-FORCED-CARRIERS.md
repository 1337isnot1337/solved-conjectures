# Bollobás–Eldridge–Catlin: route forced pairs with distinct target carriers

**Status:** Proved exact-product structured case. The target may have nonzero edges between parts. No large complement matching beyond the minimum mandatory size is assumed. Direct written self-audit only; no independent mathematical review, Lean, priority claim or unrestricted resolution.

Let $`A,B\ge4`$ be the degree caps plus one, and let both graphs have order AB−1. The source H has B parts with sizes $`A+x_i`$ and $`|x_i|\le A/2`$. The target F has A parts, one of size B−1 and all others of size B. Put $`U=\sum_i(x_i)_+`$ and assume $`U\le A-1`$. Let the external degrees be at most $`\delta A`$ in H and $`\delta B`$ in F, for a sufficiently small absolute positive δ. The graphs pack.

The theorem accepts parts whose complements have the smallest possible matching number and does not require randomizing the vertices of those pairs. The total positive deviation is restricted so the carrier columns can be distinct.

## Distinct carrier columns

Start with one position per cell of the B-by-A grid. Choose U distinct target columns of order B. Assign one of these columns to each extra position needed by a positive row, and double that row's cell there. For each column doubled this way, delete one position in a deficit row. Also delete one position in the short target column in a deficit row. Distribute the U+1 deletions among deficit rows according to their magnitudes, which sum to U+1. Every deletion uses a different column and no positive row. Thus the slot counts are exact and there is at most one double anywhere in a target column.

In a positive source part of size A+d the internal complement has minimum degree at least d. Its matching number is at least d: otherwise two unmatched vertices have at least 2d incidences with matching edges, but each edge can receive at most two incidences or there is a length-three augmentation. Two unmatched vertices exist because $`d\le A/2`$. Choose d such nonedge pairs and pin their endpoints into that row's double cells. Both pins in any column are therefore nonadjacent in H.

Independently permute the remaining labels in each source row over its free positions, and all labels within each target column over that column's positions. A free source label has weight at most 2/A, since its pool size is A−d in a positive row and its full part order otherwise. A target label has weight at most 2/B. A pin has weight one and is available only at its fixed position. For any fixed position the total possible-label weight on each side is one. A given free source label has at most one possible position in any specified target column.

## Canonical bad events and charges

First forbid all placements that put a free source vertex into the target column of a pinned *exterior* H neighbor. These are events in the source permutation alone. For a fixed free label the probability sum is at most $`\delta A(2/A)=2\delta`$. For a fixed free position in column j, its forbidden labels are among the exterior H neighbors of the at most two pins in j. Their probability sum is at most $`2\delta A(2/A)=4\delta`$. There is no ordinary source position in a doubled cell, so no internal edge to a pin can lie in the same target column.

Consider now only these additional conflict events:

- An exterior H edge with two free endpoints conflicts with any F edge.
- Any H edge conflicts with an exterior F edge.

This list suffices. Edges with two pinned H endpoints and internal F cannot conflict, because the only two pins in a target column form a nonedge. Conflicts involving one H pin and internal F are covered by the simple source-only events if the H edge is exterior, and are impossible if it is internal. Internal H against internal F is excluded by the usual cell rule.

Every conflict canonical event specifies the occupied positions and the free objects in the relevant permutations; fixed pins contribute probability weight one and no dependency coordinate. It has probability at most four times the product of its endpoint weights, allowing for two specified placements in a pool. To bound the charge to any free label or free slot, anchor one occupied position. Summing over possible positions of a fixed label cancels its weight; summing over possible labels at a position costs one on each side. It remains to sum over endpoints of the two edges.

For the first type, the other H endpoint is free and exterior, of total weight at most 2δ. The full F neighbor weight is at most $`1+2\delta`$: at most one total inside the column and at most 2δ outside. Restricting to feasible position overlaps can only lower this charge.

For the second type, first choose the exterior target neighbor y of the anchored F label. Its total weight over choices is at most 2δ. Fix y's target column. Free H neighbors of the anchored H label have total weight at most $`1+2\delta`$ inside its source row versus outside. Each such label has at most one possible position in y's column. The pinned H neighbors can contribute at most two more, because they are restricted to their fixed positions and there are at most two pins **in that column**. This bounds the remaining endpoint sum by $`3+2\delta`$, regardless of how many pins the H label sees across all columns.

Thus each free dependency coordinate is touched by probability mass O(δ), with the endpoint-order and four-factor constants absorbed. Each bad event has at most eight such coordinates. For sufficiently small δ the canonical-injection lopsided local lemma with weights twice the atomic probabilities avoids all events. Individual atomic probabilities admit this choice: a two-endpoint conflict specifies two distinct labels on the target side, whose smallest pool has size at least three, and source-only events have probability at most 1/2 (in fact they are absent when $`\delta A<1`$). All graph edges are now packed.

If F is a disjoint union of its full cliques, its unrestricted exact packing statement is already equitable coloring by Hajnal–Szemerédi; see [Kierstead–Kostochka](https://doi.org/10.1017/S0963548307008619). The point here is that F may have arbitrary internal edges and a nonempty bounded exterior interface, and the forced source pairs are routed rather than padded. The [fixed-grid obstruction](FIXED-DOUBLE-GRID-OBSTRUCTION.md) explains why the distinct-carrier step is important. This proof credits the injection lemma of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63), the conjecture of [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin, and the asymptotic theorem of [Kim–Liu](https://arxiv.org/abs/2612.10346). The targeted literature check does not establish priority.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/30d586f1132a59f8bc56b49d76173632b72dbf3e/research/bec-distinct-forced-pair-carriers.md). [Audit](AUDIT.md#forced-nonedge-carriers).
