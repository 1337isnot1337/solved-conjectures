# Bollobás–Eldridge–Catlin: near-clique recognition with low-degree vertices

**Status:** Proved exact-product packing from input-local degree and neighborhood conditions, with no supplied partition. It allows arbitrarily many low-degree vertices, including a remainder of any size. Direct written self-audit only; no independent mathematical review, Lean, priority claim or unrestricted resolution.

Fix $`0\le\rho<1/2`$ and use $`\eta=(1-2\rho)/5`$ and $`\alpha=\eta/2`$ as in the [near-clique recognition theorem](https://github.com/1337isnot1337/solved-conjectures/blob/fb8c40b7d84231953e56657b808025eeed291f8e/research/bec-near-clique-recognition.md). Suppose a graph with degree cap A−1 has every vertex of one of two types:

- a high vertex, with closed neighborhood size at least $`(1-\alpha)A`$ and at most $`\rho A`$ missing unordered pairs in its open neighborhood;
- a low vertex, with degree at most $`\delta A`$.

Use the same assumption with B in the second graph. For sufficiently small absolute δ (also small compared with $`1-\eta`$) and sufficiently large A and B depending on ρ, if $`AB\le n+1`$ the two n-vertex graphs pack.

## Build the parts, including low remainders

The strong-edge components of the high vertices satisfy the earlier recognition theorem. A low vertex cannot be a strong neighbor of a high vertex, since its closed neighborhood is smaller than $`(1-\eta)A`$. The weak-edge count for a high vertex still includes all its low neighbors. Thus the diameter and missing-pair witness proofs are unchanged: on the H side every high component has order between A/2 and A, and exterior degree at most the constant b from that theorem.

Divide the low vertices arbitrarily into parts of size A and a final part of the remaining size. If the latter has size at least A/2, treat it as regular; if it is nonempty and smaller than A/2, call it special. Do this on F using B. There is at most one special part per graph. Every regular part has size at least half its cap-plus-one parameter, and each part has exterior maximum degree at most $`\delta A`$ or $`\delta B`$ once the caps are sufficiently large, since high pieces have exterior bound b and low pieces have the total degree bound.

## Simple grid and pinned remainders

Use the [simple-grid degree criterion](https://github.com/1337isnot1337/solved-conjectures/blob/f544d24ddfdcc6a283c8b6b94f69b255b9143e8e/results/bec-matched-triangle-factors/TWO-SIDED-SPARSE-INTERFACES.md), but forbid the cell at the intersection of the two special parts if both exist. Without the forbidden cell the column capacity sum for k rows is n when $`k\ge B`$, and at least $`kn/B>kA-1`$ when $`k<B`$. The forbidden cell can decrease this sum by at most one and only for row subsets containing the special row with k no larger than the special column's size. In that case $`k<B`$ and the actual row demand is at most $`kA-1`$ because the special row has order below A. Thus all flow cuts still hold. In particular each special row or column sends its vertices to distinct opposite parts, and the two special pieces do not share a position.

Pin the labels in each special part to its assigned positions arbitrarily. Permute the free labels uniformly within every regular part. Each opposite part contains at most one pin of a graph, and no position pins both graphs. Free endpoint weights are at most 2/A or 2/B. A special part has no free coordinates, so its small size never appears in a reciprocal free weight.

The [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/c1402b5d957ee2a9a6f962611b2254e67806984d/results/bec-matched-triangle-factors/TWO-SIDED-FORCED-CARRIERS.md) applies with at most one pin per opposite part and the exterior degree fractions from above. For completeness, unary bans disallow a free label sharing the opposite part of an adjacent exterior pin. At a fixed label these bans have total weight O(δ) by its exterior degree; at a fixed slot there is at most one relevant pin and its exterior neighborhood has size at most $`\delta A`$ or $`\delta B`$. Internal–internal conflicts are impossible because the grid is simple. In an exterior–internal conflict, an exterior pin case was excluded by the unary bans and the two-free case charges an exterior weight O(δ). In a simultaneous exterior conflict the other position has at least one free side, so its exterior free neighbor weight is O(δ); when the opposite neighbor is pinned, any fixed part contributing to the free-side sum has at most one opposite pin. This gives the same O(δ) anchored sum as the two-sided audit. Fixed labels use no permutation coordinates. The canonical-injection local lemma avoids all bad events for small δ.

This removes the uniform near-regularity requirement on the entire graphs, at the expense of an explicit gap between the two allowed degree regimes. It does not handle an arbitrary middle band of degrees or arbitrary neighborhoods of high vertices.

**Attribution.** The near-clique step is related to [Harris–Schneider–Su](https://groups.csail.mit.edu/tds/papers/Su/coloralg50.pdf); the random injection method is due to [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Original BEC attribution: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for unrestricted asymptotic and bounded-cap exact cases. A targeted primary-source search did not establish priority.
