# Bollobás–Eldridge–Catlin: joint routing with an oversized base grid

**Status:** Proved exact-product packing when the counts of partition pieces need not equal the opposite caps plus one. Direct written self-audit; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Let A and B be the degree caps plus one, and let both graphs have order $`n=AB-1`$. The source H has P parts and the target F has Q parts, where $`P\ge\max(B,32)`$ and $`Q\ge\max(A,32)`$. Write their orders as $`Q+x_i`$ and $`P+y_j`$ respectively, and assume $`|x_i|\le Q/32`$ and $`|y_j|\le P/32`$. Their deviation sums are both $`-T`$, where $`T=PQ-n`$ is positive. Let $`D_H^-,D_F^-`$ be the largest negative deviation magnitudes on the two sides. Assume either

~~~math
T\ge D_H^-D_F^-,
~~~

or there are at least T negative parts on each side. These sufficient tests can be replaced by the existence of the common deletion layer specified below.

Write $`U_H,U_F`$ for the positive-deviation totals, $`K_H=\max(1,\lceil2U_H/Q\rceil)`$, $`K_F=\max(1,\lceil2U_F/P\rceil)`$ and $`K=\max(K_H,K_F)`$. For sufficiently small absolute positive δ, exterior degrees at most $`\delta Q/K`$ and $`\delta P/K`$ in the two graphs imply packing. The routing uses only the mandatory internal nonedge pairs, which exist from the degree caps. There is no requirement on the number of neutral parts.

## Common deletion layer

Make a bipartite graph of T deleted cells, using only negative rows and negative columns and with no degree exceeding the corresponding negative deviation. Both negative-deviation sums are their positive total plus T, so one can truncate the negative demands independently to total T. If $`T\ge D_H^-D_F^-`$, these truncated sequences have a simple realization: for k rows, if $`k\le D_F^-`$ then the sum of the truncated column minima is at least $`kT/D_F^-\ge k D_H^-`$, and if k is larger it is the full T. These are the integral flow inequalities. If there are at least T negative parts on each side, instead take any matching of size T. In either case subtract the common degrees from the negative deficits. The residual deficits now equal the positive totals separately.

## Joint routing on the remaining cells

Use the paired-token construction of the [linear-profile joint-routing theorem](https://github.com/1337isnot1337/solved-conjectures/blob/ba3f2e8e4af2dfbb90d5cfdf39dfdd49273361cf/research/bec-joint-routing-linear-profiles.md). In an oversized H part of size Q+d the internal complement has minimum degree at least Q+d−A≥d. Its mandatory d disjoint nonedges exist by the matching augmentation argument; the F side uses $`P\ge B`$. Bijection-match each mandatory pair to a residual negative token on its own side.

For an H object and its associated token, put one addition at their selected column in the positive row and one deletion in the negative row. Greedily select a carrier despite at most Q/2 full colors. In addition to avoiding another object in its positive row, H adjacency to earlier objects, and another deletion in the token row, avoid the common deletion cells in the token row. The latter contributes at most $`Q/32`$ colors, and the total of these non-saturation conflicts is at most $`3Q/32+2e_H`$. Thus a color is available for small δ. There is no common deletion in a positive row. Carrier pins are independent in H.

Transpose the argument for F, with palette size P. Also avoid any row where the requested addition would meet an H addition, or the requested deletion would meet an H deletion. These add at most $`2K_H`$ exclusions. Since $`U_H\le PQ/32`$, one has $`2K_H\le2+P/8\le P/4`$. The sum of all bounds is at most $`P/2+3P/32+2e_F+P/4<P`$ for small δ. Thus F carriers are feasible and their pins are independent in F.

Every remaining overlap cancels one plus and one minus, returning the cell to single occupancy and releasing the pins of the canceled plus. The common deletion layer remains unchanged. Each row and column receives exactly its signed deviation, with no position pinned on both sides and at most 2K pins in either opposite part. The free pools have sizes at least Q/2 and P/2. The [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) depends on these pool sizes and the exterior fractions divided by K, not on equality of part counts with cap parameters. It applies with Q and P as the reference sizes. This proves the assertion.

For instance in a growing balanced family with P and Q exceeding B and A by small fixed relative fractions, the unused grid capacity can be a positive fraction of AB and still meet the common-deletion test. This is a structured theorem, not an unrestricted degree-product argument. The construction does not cover a **smaller** base grid $`PQ<n`$, where additional common positions instead of deletions are needed.

**Attribution.** The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The common layer uses integral bipartite flow; the conflict audit uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for the general asymptotic result and exact bounded-cap regime. A targeted check did not establish a priority claim or verify an unrestricted resolution.
