# Bollobás–Eldridge–Catlin: enlarge small pair pools without moving the grid

**Status:** A proved improvement to the signed-grid packing criterion, not a resolution of unrestricted BEC. Direct written self-audit only; no independent mathematical review, Lean, or priority claim.

A signed incidence grid has cells with zero, one or two positions. A double cell is oriented to one graph and must receive an internal nonedge on that graph's side. Every part has exactly as many positions as vertices. This includes the [automatic bounded-deviation grids](https://github.com/1337isnot1337/solved-conjectures/blob/24be8ee1d1ce7afd907f4109ebfd508ece204e3a/research/bec-all-bounded-deviation-grids.md). Here the grid is given, with no added routing restriction.

Fix $`0<\kappa\le1/4`$. In a part P of order m with d outward-oriented pair positions, assume, when $`d>0`$, that $`d\le m/4`$ and the internal complement has a matching of size at least $`\max(d,\lfloor\kappa m\rfloor)`$. On each side, for every vertex u require the exterior weight condition

~~~math
\sum_{v\in N_{\mathrm{ext}}(u)}\frac{1}{|P(v)|}\le c\kappa
~~~

for a sufficiently small absolute positive c, where P(v) is v's part. Then the graphs pack. The exterior budget depends on part orders and a lower bound on internal complement matching capacity, not on the smallest **required** pair count. No minimum pair count tending to infinity is needed.

## Enlarge the permutation pools

Keep the d mandatory pairs of positions. All other positions in this part are currently individual positions, including the two positions in any double cell oriented to the opposite graph. Let $`t=\max(d,\lfloor\kappa m\rfloor)`$. Arbitrarily group $`2(t-d)`$ of the remaining individual positions into $`t-d`$ two-position groups. These extra groups are unrestricted: they can span different cells of this part. There are enough positions since $`t\le m/4`$. Fix an order of endpoints in every group.

Select t disjoint internal nonedges. Randomly permute these pair objects among all t groups, mandatory or extra, and independently permute the other labels over the remaining $`m-2t`$ singleton positions. Different parts and sides use independent permutations. If d is zero just use one permutation on all m vertices. No cell occupancy changes, and every double cell still gets its required nonedge from the side to which it is oriented.

Give each label the reciprocal of the size of its permutation pool. Paired labels have weight $`1/t`$ and the rest have weight $`1/(m-2t)`$. Here $`t\ge\kappa m/2`$: for $`\kappa m\ge 2`$ use the floor, and otherwise use $`d\ge1`$. Also $`m-2t\ge m/2`$. Thus every label in P has weight at most $`2/(\kappa m)`$. Total label weight in an entire part is at most three: two from the pair pool and one from the singleton pool. At a fixed position the available labels have total weight one, since each object contributes one possible label at the fixed endpoint index. The exterior weight condition in the theorem therefore gives exterior label-weight sum at most 2c at each vertex.

## Conflict audit

An internal–internal conflict is impossible: the shared grid cell would have to be doubly occupied and one side then has a forced nonedge. In every edge conflict, the two labels on each side belong to distinct permutation objects. This stays true for an extra group spanning cells, because all its assigned objects are nonedges, regardless of the cells used. Consequently every canonical event prescribes at most two object placements per pool and has probability at most four times the product of its four endpoint weights.

For a fixed label, sum first over all positions it can occupy and over the possible opposite labels. The former cancels its own weight and the latter contributes total weight one at each position. A charge at a fixed position similarly sums the admissible labels there with total weight one on each side. In either charge the sums over the two other endpoints use the weighted neighborhood bounds: at least one endpoint is an exterior neighbor, contributing at most 2c; the other contributes at most $`3+2c`$. Summing both possibilities and constant orientation factors gives O(c). An object or group uses at most two endpoint charges, so the sum of probabilities adjacent to any atomic event is O(c) at its at most eight dependency coordinates. The canonical-injection lopsided local lemma with charges twice the event probabilities applies for small c, exactly as in the [oriented grid proof](https://github.com/1337isnot1337/solved-conjectures/blob/debb19c16d5cd2e244e4da0db5f3d065c8186f52/research/bec-oriented-double-slot-grid.md). No conditioning on the actual occupants of the mandatory groups occurs.

In the bounded-deviation grid class with $`\min(A,B)\ge8(D+1)^2+D`$, the mandatory counts on a side are exactly the positive deviations. They satisfy $`d\le |P|/4`$. Thus a fixed positive fraction of each overfull part's order in complement matching capacity permits exterior maximum degree a small fixed fraction of the original cap, even when every required pool has d=1. This improves the [spread-selection route](https://github.com/1337isnot1337/solved-conjectures/commit/f07b0027d69927911d5e435231b180077aba8309), which used growing mandatory pools for concentration. When the internal complement has only a tiny matching, this enlargement does not apply.

**Attribution.** BEC is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. The lopsided dependency theorem for canonical injections is due to [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63); the arbitrary-host asymptotic result is [Kim–Liu](https://arxiv.org/abs/2612.10346). A targeted check did not identify this enlargement in those sources or verify an unrestricted resolution. No novelty claim is made.
