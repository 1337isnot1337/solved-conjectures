# The first growing interval in every higher uniformity

Let $`r\ge5`$ be fixed and $`k=\lfloor r/2\rfloor`$. For the unavoidability function in [Question 6.1](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=27) we obtain
```math
 \boxed{\displaystyle
 \mathrm{un}_r(n,e)\asymp_r
 \max\{1,(e/n^k)^{1/(r-k)}\}
 \qquad (1\le e\le n^{k+1}).}
```
In particular the four-uniform formula in [Bucić et al., Theorem 1.1(ii)](https://arxiv.org/pdf/2011.12944v2#page=2) does not continue in the same way in higher even uniformities. The obstruction is a product of two systems of polynomial evaluations.

## Lower bound

For $`e\ge n^k`$ put $`B=(e/n^k)^{1/(r-k)}`$. By [Bradač, Bucić and Sudakov, Theorem 1](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=3), the Turán number of an r-uniform sunflower of kernel size k with t petals is $`O_r(n^k t^{r-k})`$. For odd r this is their balanced case. For sufficiently large B take $`t=\lfloor c_r B\rfloor`$ with a sufficiently small positive constant. This gives $`\gg_r B`$ edges in a single pattern occurring in every host. One edge suffices for bounded B or for smaller positive e.

## Ordering and degree bounds

By monotonicity we need the upper bound only for $`n^k\le e\le n^{k+1}`$. Let H be unavoidable. We may use hosts with at least e edges, since they can be trimmed to e. The following consequences of [the backward-degree order and the polynomial blocks](interval-upper.md) apply here.

1. The graph of pairs in H has bounded degeneracy. Indeed the proof using the r-cliques of a random graph of edge probability $`n^{-1/(2\binom r2)}`$ applies since $`e\le n^{r-1}`$. Order the vertices with boundedly many earlier neighbours each. In the increasing listing of an edge, any one vertex then determines its predecessors up to bounded choice. We may move boundedly many prescribed vertices to the front.
2. Every j-set of vertices with $`j=k`$ or $`j=k+1`$ lies in
```math
 O_r\left(\max\{1,(e/n^j)^{1/(r-j)}\}\right)
```
   edges of H. Indeed use the field construction with field order Q a power of two rounded down from $`\eta\min\{n,(n^r/e)^{1/(r-j)}\}`$, with $`\eta`$ sufficiently small. The r classes each contain Q groups of size $`\lfloor n/(rQ)\rfloor`$. A polynomial of degree below j evaluated at r different points specifies one group in each class. Its block contains every crossing edge on those groups. The $`Q^j`$ blocks have disjoint edge sets and give at least $`(2r)^{-r}n^r Q^{j-r}\ge e`$ edges in all. Any j vertices lying in one edge determine its block. The edges through them thus span $`O_r(n/Q)`$ vertices, and their number is bounded by a constant times that count by considering their last vertices in the order.
3. We can restrict to a subfamily of at least a constant fraction of H with $`r-k-1`$ common vertices. In a host choose a sufficiently large constant number of disjoint sets of this size. Extend each with every $`(k+1)`$-set outside the union of those sets. This gives at least $`n^{k+1}`$ edges. Keep the largest class in one embedding of H, grouped by the prescribed set. The resulting subfamily remains unavoidable.

If $`r=2k+1`$, the common set in point 3 already has size k. Point 2 bounds the subfamily by $`O_r(B)`$, finishing the odd case.

## The product obstruction for even uniformity

Let $`r=2k`$ with $`k\ge3`$. Work in the subfamily with $`k-1`$ common vertices and order these first. There are only $`O_r(B)`$ possible first k vertices as ordered tuples. To see this use a further host with exactly k special vertices per edge, taken in all possible ways from a set of $`\lceil C B\rceil`$ special vertices. The other k vertices of the edge are arbitrary ordinary vertices. Since $`B\le n^{1/k}`$, this gives at least e edges for large enough constant C. Each edge in the embedding has some special vertex in position k or later. The bounded number of predecessors gives the asserted tuple count.

Now make a different host. As before, take $`2k`$ classes, with Q groups of size $`\lfloor n/(2kQ)\rfloor`$ in each, where Q is a power of two rounded down from $`\eta n`$. Split the classes into two groups of k classes each. In the first half evaluate a polynomial of degree below two at k distinct field elements. In the second half independently evaluate a polynomial of degree below $`k-1`$ at k distinct field elements. Each pair of words specifies groups in the classes. Use all crossing edges on those groups. Distinct pairs of words give disjoint families of edges, and in total there are
```math
 Q^{k+1}\lfloor n/(2kQ)\rfloor^{2k}
 \ge (4k)^{-2k} n^{2k} Q^{1-k}
 \ge n^{k+1}
```
edges for sufficiently small fixed $`\eta`$. The group sizes are bounded.

In one embedding into this host, partition the edges by the permutation assigning their ordered positions to the classes. There are at most $`(2k)!`$ parts. Consider a single part. Within either half, knowing as many positions as the dimension of its polynomial system determines the word and hence each remaining position of the half up to bounded choice.

* Suppose the first $`k-1`$ positions already meet one of the dimensions. That half still has an unused position, since each half has k positions. Its vertex is determined up to bounded choice by the common vertices. That vertex determines its predecessors up to bounded choice. Thus there are boundedly many possible first k vertices in this part. Each such tuple lies in $`O_r(B)`$ edges by point 2.
* Otherwise the first $`k-1`$ positions occupy exactly one place in the first half and $`k-2`$ in the second. At position k one of the dimensions is reached. Both dimensions are strictly smaller than k, so there is still an unused position in that half. For each possible first k vertices its vertex is determined up to bounded choice. Consequently there are boundedly many possible first $`k+1`$ vertices per first k vertices. By point 2 each such longer tuple lies in boundedly many edges. Use the $`O_r(B)`$ bound on the number of first k vertices from the special-set host.

The order of the pattern and its tuple counts are intrinsic once the order is fixed. The embeddings in the various hosts need not agree. Summing over the parts and restoring the bounded loss in point 3 proves the even case.

For $`k=2`$ the first dimension would be the entire first half. Reaching it need not determine any later vertex. This is the precise obstruction to using this argument in uniformity four.
