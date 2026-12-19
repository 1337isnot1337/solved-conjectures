# Bundle-constrained exact-threshold BEC packing

**Status:** Proved structural partial. Direct written audit only. No independent review, Lean certification, priority claim, or unrestricted BEC resolution.

Let red and blue have $Ls$ vertices. Blue has $L$ clusters of size $s\ge2$. Partition the cluster indices into bundles of size $P\ge2$, where $P$ divides $L$. Red has blocks of sizes $k_i L$ with $\sum_i k_i=s$, and $1\le k_i\le K$. Each block has an equitable proper $L$-coloring; all its classes have size $k_i$. In each block label exactly $P$ of its colors by each bundle. The packing must map red into blue respecting these given labels, not labels chosen after inspecting the packing.

Let $\Delta$ bound the full maximum red degree. Let $\rho$ bound, at each red vertex, the number of neighbors in any one bundle of red colors, whether or not they belong to its block. Let $r_0$ bound the **external-to-its-block** red neighbors of any vertex whose colors are labelled by the vertex's **own bundle**. Let $b,d$ bound the internal-to-its-cluster and external blue degrees. Let $d_0$ bound, at each blue vertex, the number of external blue neighbors in any one bundle. Write $U=\Delta d_0+br_0$ and $V=d\rho+br_0$. Then the graphs pack respecting the bundles if
```math
32(KU+V)\le Ps.
```

Thus the allowed color-slot graphs may be disjoint unions of balanced complete bipartite blocks with only $P$ choices per color, even when $P=o(L)$. The gate is more than a direct use of the list-size bound from the [dense allowed-slot theorem](https://github.com/1337isnot1337/solved-conjectures/blob/892d3a78e9a272b4829e5a4d7b1cd00db244ae48/research/bec-dense-allowed-red-color-slots.md): it exploits the bundle labels in the collision counts.

## Product placements and degree counts

Give red block $i$ its fixed $k_i$ rows in the $s$ by $L$ grid. For each block and bundle uniformly permute its $P$ colors onto that bundle's columns; do this independently between all block-bundle factors. Each local color's vertices have fixed row ranks. Independently permute each blue cluster onto all $s$ rows of its column. Match the occupants of each cell.

An internal red edge has distinct colors in its block and cannot be assigned to one column; it therefore cannot collide with an internal blue edge. A compatible collision has two red and two blue prescriptions. The probability is at most $2/(P^2s^2)$: prescriptions in distinct factors have independent probabilities, and at most one side can repeat a factor. If two red assignments share a factor they are from the same block-bundle, so a repeated blue factor is impossible. The correction for one repeated factor is at most two.

For a fixed red domain endpoint choose at most $K$ vertices of that color. For each red neighbor, an external blue edge must run from a first column in the first endpoint's bundle to a second column in the neighbor's bundle. There are at most $Ps d_0$ oriented choices of such an edge. An internal blue edge is possible only if the red neighbor is in the given vertex's own bundle and outside its block, with at most $r_0$ such choices of neighbor and at most $Ps b$ blue choices. Thus the count is at most $KPsU$. At a fixed red range endpoint the first column is known, and its red block-bundle provides at most $KP$ candidate first vertices. For each, the external and internal blue edge counts per red neighbor are now at most $s d_0$ and $s b$ respectively. This gives the same bound.

For a fixed blue domain endpoint, fix its blue vertex. A first red vertex must be of a color in the bundle of that column. Across every red block there are $P$ such colors and exactly $Ps$ such red vertices in total. For an external blue edge, the second bundle is determined by the neighbor's column, and there are at most $\rho$ red neighbor choices per candidate first red vertex. There are at most $d$ such blue neighbors. For internal blue, there are at most $b$ choices, and at most $r_0$ eligible red choices per candidate. The resulting count is $PsV$. At a fixed blue range endpoint there are at most $s$ candidate blue first vertices, and at most $P$ candidate red first vertices of that fixed slot's rank, one per color from its block-bundle. The same neighbor split gives $PsV$.

As in the [canonical product coupling](https://github.com/1337isnot1337/solved-conjectures/blob/536b2046a69aae390d7481f5e45ec2df8692d24a/research/bec-orthogonal-two-sided-clusters.md#local-lemma), join events sharing a permutation endpoint and give each weight twice its probability. The sums at fixed red and blue endpoints are at most $4KU/(Ps)$ and $4V/(Ps)$. Each event uses at most four endpoints on either side. The hypothesis makes the total adjacent weight at most one half, so the lopsided local lemma produces an assignment with no collision.

## A growing-support regime with no small global red external degree assumption

Set $L=s+2$, $\Delta,b\le s$, and $K$ bounded. Fix any constant $C>0$ and suppose
```math
\rho\le CP,\qquad r_0,d_0\le\varepsilon P,\qquad d\le\varepsilon s .
```
Then $U\le2\varepsilon Ps$ and $V\le(C+1)\varepsilon Ps$. Taking $\varepsilon\le1/[32(2K+C+1)]$ suffices, whatever the proportion $P/L$. If actual maximum degrees are both $s$, this is the exact BEC threshold. The total red external degree can equal $s$; only same-bundle external red neighbors face the small bound. A vertex may have many external neighbors in other bundles. The formulation requires actual dispersion into bundles; one cannot substitute an average across bundles for either $\rho$ or $d_0$ without a further argument.

The result uses proper equitable local colorings, which exist at this threshold by [Hajnal–Szemerédi](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/short-proof-of-the-hajnalszemeredi-theorem-on-equitable-colouring/5530A5AACBD8246D6B0D7E9A85810FD2). The local lemma is in the tradition of [Lu–Székely](https://people.math.sc.edu/lu/papers/randinj.pdf). The current full-resolution scope remains [Kim–Liu](https://arxiv.org/abs/2612.10346v1), [Lin–Yang](https://arxiv.org/abs/2612.05794v1), and the [Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044). This note neither constructs suitable bundle labels for arbitrary instances nor makes a priority claim.
