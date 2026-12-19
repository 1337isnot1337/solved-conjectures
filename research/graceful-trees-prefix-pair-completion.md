# Graceful Tree Conjecture: prescribed leaf completion with prefix quotas

**Scope:** exact fixed-label one-parent completion and a sufficient constructive test for many prescribed parents on an unbounded class. This does not settle the conjecture for arbitrary trees. Direct written self-audit only; no independent review, formal verification, or priority claim.

## Consistent cores and greedy prefix quotas

A rooted labeling of a tree is consistent if its vertex labels are distinct nonnegative integers, the root has label zero, and the positive labels as a multiset equal its edge differences. A graceful core with the root at zero is one example. Given any consistent core f with maximum rank R, scale all labels by a positive integer K. Assume the target tree is obtained by adjoining prescribed leaves to this core and has N edges, with N at least KR. The scaled ranks stay fixed. Write d_a for the number of prescribed new leaves at the vertex of unscaled label a>0, using d_a=0 where there is no such vertex. The number at the root is also prescribed.

A seed assigns some prescribed new leaves at the nonroot vertices to distinct unused labels in [1,N], with their differences as a multiset equal to those seed labels. Suppose that after seeding the deficit at each nonroot vertex is even, 2c_a. For each a define P_a as the number of unordered pairs of *distinct* unused integers {x,Ka−x} with 0<x<Ka, after excluding all scaled core and seed labels. The pairs counted by P_a form a matching on their label set. If for every positive c_a one has
```math
c_a+2\sum_{b\lt a}c_b\le P_a,
```
then the prescribed target is graceful with the originally given root still labeled zero.

To prove this, process the positively loaded vertices in increasing a. An earlier assigned pair uses two labels, so forbids at most two members of the matching at the current parent. At least c_a permissible pairs remain; use any c_a of them. With parent rank Ka, the two new differences are exactly the two new labels in reversed order. After all nonroot demands have been fulfilled, assign every unused positive label in [1,N] to a new leaf at the root. The number of such labels is exactly the remaining root demand, because the target has N+1 vertices. Each root leaf gives its own label as its difference. The core, seed, allocated pairs, and root leaves therefore have differences 1 through N exactly once.

For explicit estimates, the pool before seeding has at least floor(a(K−1)/2) pairs at a: take the labels in [1,Ka−1] not divisible by K, which are closed under reflection about Ka/2, and remove the possible fixed point. A seed label in this range can block at most one pair.

## Exact one-parent completion for a fixed core

Suppose only the root and one other vertex of fixed rank p receive new leaves. Let P count the unused distinct pairs {x,p−x} with 0<x<p, and let epsilon be one if p is even and p/2 is not occupied by the core, zero otherwise. Then the prescribed nonroot demand d is feasible with these core labels exactly when d is even with d≤2P, or d is odd with epsilon=1 and d≤2P+1.

For necessity, in a graceful labeling the total label/difference multisets agree. Cancel the scaled core contributions and all root leaves. Thus, on the new nonroot leaf labels X, the map x→|p−x| permutes X. If the largest x in X were above p, it would have no preimage in X: its only nonnegative possible preimage is p+x, which is larger. Also p and zero already belong to the core. Thus the map is reflection on X, forcing complete distinct pairs and at most the single fixed point. Sufficiency follows by choosing those pairs and that possible singleton and filling at the root.

## Seeds for odd demands and a linear-size regime

If K is even, a single odd-index a may be seeded with the unused label Ka/2. An opposite-parity pair of positive indices a<b can be seeded together, even though one of them is even. Put x=K(a+b)/2 at the parent of rank Ka and y=K(b−a)/2 at the parent of rank Kb. The differences are y and x. These labels are not divisible by K and do not coincide. A triple of distinct indices with odd total and strict triangle inequalities can also be seeded: solve x1+x2=Ka1, x2+x3=Ka2, x3+x1=Ka3 and attach xi to parent ai. The resulting differences cycle through the three labels. The labels are positive, distinct, and again not divisible by K. Seed blocks may be combined if their selected labels are disjoint; the statements do not claim that arbitrary odd-demand patterns admit such a seed.

For an even-demand corollary, put c_a=d_a/2 and set L to the largest ceiling of (c_a+2 sum of earlier c_b)/a over loaded sites. Taking K=2L+1 needs no seed, and N≥(2L+1)R suffices. This requires no bipartite separation of the core's labeling. For example, if all nonroot demand is at labels at least R/2 and its total is q, then L≤ceil(2q/R), so N≥4q+3R suffices. When the core is graceful, R is its edge count. This gives a linear-size extension criterion under an explicit distribution hypothesis, not a uniform bound for arbitrary leaf prescriptions.

## Prior art and audit

[Rosa’s beta-valuation formulation](https://mathconjectures.com/references/Rosa1967Graceful) gives the original framework. [Lapierre and McGuinness](https://faculty.tru.ca/smcguinness/graceful5.pdf) develop attachment theorems from bipartite graceful labelings and the classical pair transfers. [Younso](https://hexagonmath.org/pdf/2611.01141v1) uses consistent cores and pair completion in an all-distributions threshold, and the newer [quadratic-threshold preprint](https://aixiv.science/abs/aixiv.261213.000019) claims a stronger such bound. The result here is a direct rank-dependent quota test and exact fixed-label one-parent characterization, not an improvement to the general quadratic threshold. The target as a whole remains open despite [the near-graceful theorem](https://arxiv.org/abs/2511.11331) and [the supertree bound](https://arxiv.org/abs/2611.01340). Priority for the exact quota formulation is unverified.

The direct audit checked all label counts, the reflected-pair necessity, blocked slots per earlier pair, the root count, and the collision condition for mixed odd seeds.
