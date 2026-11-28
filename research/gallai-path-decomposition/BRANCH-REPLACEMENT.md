# Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch $`H_i`$, take the complement union of all other branches as the retained side. If $`d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by $`d_i`$ leaves at exact additive cost $`q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most $`\lceil D/2\rceil`$ must have $`|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces $`c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put $`h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least $`h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least $`3h`$ vertices if none is dominant, and at least $`2h+2`$ otherwise. For $`n\ge5`$ both exceed $`n-1`$ (check even and odd order separately); for $`n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.

Related prior cut-vertex arguments in [Botler–Jiménez–Sambinelli](https://doi.org/10.1016/j.disc.2019.01.020) and [Zhang–Liu–Hong, §2.1](https://arxiv.org/html/2611.21673v1) splice endpoint paths in special host classes. The identity here computes the unrestricted path number for any collection meeting at one vertex. It does not settle the two-connected case or claim priority for the elementary splice operations.

## Exact bridge criterion

If connected disjoint graphs $`A,B`$ are joined by a single bridge at ports $`u,v`$, write $`A^+,B^+`$ for the corresponding one-leaf augmentations. Then
```math
p(G)=p(A^+)+p(B^+)-1.
```
Cut the bridge in any partition and replace it by two virtual stubs. This increases the total number of paths by one. Conversely, glue the two unique stub paths of arbitrary local optima: the original vertex sets are disjoint.

In a minimum-order, minimum-edge counterexample, if both sides of the bridge have at least two vertices, their augmentations have smaller order. Unless both sides are even, the sum of their Gallai ceilings minus one is at most the ceiling for $`G`$. If both sides are even, each augmented cost must be exactly one over half its side order. Since a singleton stub costs at most one, each side has ordinary path number exactly half its order, and no ordinary optimum can expose the bridge port. Doubling either side and connecting its two ports by a bridge produces a counterexample. In the smallest counterexample the sides thus have equal orders, and equally many edges by the tie-break. The total order is divisible by four. A second nonpendant bridge cannot split the order in half, because it is wholly on one side of the first balanced bridge.

This also explains why Gallai, if true, implies the floor bound for every odd-order connected graph with a leaf: otherwise remove that leaf, make two copies of the remaining even-order body, and replace the two leaves by a bridge, using the identity. By the [capped probe identity](PENDANT-PROBES.md#capped-budget-at-one-port), use one leaf for an even-order body and two leaves for an odd-order body to obtain the capped rooted inequality from those floor bounds. The inequality in turn implies Gallai by its path-count cap.

[Reproducible exact-cover checker](verify_branch_replacement.py).

