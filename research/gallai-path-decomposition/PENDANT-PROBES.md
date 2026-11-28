# Pendant-edge probes for rooted path budgets

This note gives an exact conversion between an endpoint-budget question and the ordinary path number. The original [Gallai conjecture](README.md) remains open.

## Independent probes at several vertices

Let $`H`$ be any finite simple graph. For each vertex $`v`$ attach $`t_v`$ new leaves to $`v`$, with all new vertices distinct, and call the resulting graph $`H^{+\mathbf t}`$. Write $`p(\mathcal D)`$ for the number of paths of a decomposition of $`H`$ and $`e_v(\mathcal D)`$ for the count ending at $`v`$. Then
```math
p(H^{+\mathbf t})=\min_{\mathcal D}\left[
p(\mathcal D)+\sum_{v\in V(H)}
\left\lceil\frac{\max\{0,t_v-e_v(\mathcal D)\}}2\right\rceil
\right].
```

To attain the expression for a supplied decomposition, attach a leaf edge to each of as many original path ends as possible at each vertex. Both ends of one path can receive leaves: its endpoints are distinct and the new vertices are private. Group the remaining leaf edges at each vertex into pairs and possibly a singleton. These are simple paths and partition the unused edges.

Conversely, trim the leaf edges from any path partition of $`H^{+\mathbf t}`$. Every path touching an original edge has one nonempty contiguous restriction. At $`v`$ it can absorb a leaf only at an endpoint of that restriction. Each purely pendant path uses at most two leaf edges and has just one original vertex. Counting those paths gives the lower bound for the resulting restriction. This proves equality, without assumptions on the optimal partition of $`H`$.

If probes are attached only on a set $`S`$ and $`t_v\ge d_H(v)`$ for $`v\in S`$, then every term on $`S`$ is saturated. Let $`\epsilon_v`$ be $`0`$ or $`1`$ with $`\epsilon_v\equiv t_v-d_H(v)\pmod 2`$. Endpoint parity gives $`e_v(\mathcal D)\equiv d_H(v)\pmod 2`$. Consequently
```math
2p(H^{+\mathbf t})=\sum_{v\in S}(t_v+\epsilon_v)
+\min_{\mathcal D}\sum_{v\notin S}e_v(\mathcal D).
```
In particular, to compute the minimum endpoint count outside a selected vertex set, choose $`t_v=d_H(v)`$ on that set. The augmented graph has at most $`2|E(H)|`$ new vertices, so this is a polynomial-size oracle reduction.

## Capped budget at one port

For a single root $`v`$ write $`c_v(\mathcal D)=2p(\mathcal D)-e_v(\mathcal D)`$ and let $`H^{+t}`$ denote adding $`t`$ leaves there. The preceding formula is equivalently
```math
p(H^{+t})=\min_{\mathcal D}\max\left\{p(\mathcal D),\
\left\lceil\frac{t+c_v(\mathcal D)}2\right\rceil\right\}.
```
Thus for $`K\ge p(H)`$ the largest probe size with $`p(H^{+t})\le K`$ is
```math
2K-\min_{\mathcal D:\ p(\mathcal D)\le K}c_v(\mathcal D).
```
For a connected branch of order $`n`$, set $`K=\lceil n/2\rceil`$ and take $`t=1`$ for even $`n`$, $`t=2`$ for odd $`n`$. Then $`2K-t=n-1`$. The branch satisfies the [rooted induction requirement](README.md#a-rooted-reduction-for-a-minimum-counterexample) exactly when its odd-order probe has a floor-bound decomposition. This equivalence includes the cases of even terminal degree in an even branch and odd terminal degree in an odd branch. It does not assert that either case passes in general. One-leaf augmentation itself is classical; see [Zhang–Liu–Hong, §2.1](https://arxiv.org/html/2611.21673v1).

## Uncapped budget and repetition

Let $`c_v(H)=\min_{\mathcal D}c_v(\mathcal D)`$. Make $`W_r`$ from $`r\ge2`$ otherwise disjoint copies of $`H`$ by identifying their roots. Then the [cut-vertex formula](README.md#exact-composition-across-the-block-cut-tree) implies
```math
p(W_r)=\left\lceil r c_v(H)/2\right\rceil.
```
Indeed the total number of endpoint occurrences outside the common root is at least $`r c_v(H)`$ by restricting the partition to the copies. Conversely use the same $`c_v`$-minimizing decomposition in every copy. Their endpoint tokens at the root occur in equal-size parts, so cross-copy joins pair all but at most one token.

It follows that the unrestricted Gallai conjecture is equivalent to: every connected rooted graph $`(H,v)`$ of order $`n`$ has $`c_v(H)\le n-1`$. For necessity, apply Gallai to $`W_3`$ of order $`3n-2`$; if $`c_v(H)\ge n`$, its exact count exceeds that bound. For sufficiency on an ordinary graph $`G`$, attach one leaf, use that new leaf as the root, and apply the proposed rooted property. Exactly one endpoint occurs at that leaf in every decomposition, so $`c_v(H)=2p(H)-1`$. With $`n=|V(G)|+1`$ this gives $`p(G)\le p(H)\le\lceil |V(G)|/2\rceil`$. This repetition mechanism is the one used by [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012) to show that a single counterexample would obstruct even an asymptotic partition bound; no priority is asserted for it. The uncapped property is distinct from the capped induction test above.

## A rooted consequence of Fan's floor bound

Let $`F`$ be the subgraph induced by the even-degree vertices of $`H`$ outside $`S`$. Suppose each block of $`F`$ is triangle-free with maximum degree at most three, as in [Fan's corollary](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_gallai.pdf#page=9). For each $`v\in S`$ choose $`t_v=d_H(v)+1`$. All probed vertices and all new leaves have odd degree, so $`F`$ is precisely the even-degree-induced subgraph of the augmented graph. Apply Fan's floor bound and the saturated identity with every $`\epsilon_v=1`$. There is an original partition with at most $`|V(H)|-|S|`$ endpoint occurrences outside $`S`$.

For a single root $`v`$ with this hypothesis there is also a **capped** witness. If $`v`$ is odd-degree, the original graph already satisfies Fan's hypothesis; the floor bound and at least one endpoint at $`v`$ give the rooted requirement. If $`v`$ is even-degree, attach just one leaf, which removes $`v`$ from the even-degree-induced subgraph. Fan gives at most $`\lfloor(n+1)/2\rfloor=\lceil n/2\rceil`$ paths on the augmentation. The one-port formula gives a partition of $`H`$ with this path cap and $`c_v(\mathcal D)\le 2\lceil n/2\rceil-1`$. For even $`n`$ this is $`n-1`$; for odd $`n`$ round the bound $`n`$ down to $`n-1`$ since $`c_v(\mathcal D)`$ is even. Consequently the Gallai bound follows for any connected $`G`$ with a cut vertex $`v`$ at which every branch has this nonroot hypothesis. Equivalently the vertices of even degree in $`G`$ other than $`v`$ induce a graph with those allowed blocks: away from $`v`$ a branch preserves original degrees, and the branches are otherwise disjoint. The claim is an application of Fan's theorem and the one-port gluing result, not a new unrestricted bound.

The [fixture checker](verify_pendant_probes.py) compares these exact transfer formulas with direct path-cover enumeration, including the capped threshold on **both** sides of its claimed value.
