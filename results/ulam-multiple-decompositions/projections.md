# Degree bounds from projections

Use the [critical estimate's notation](README.md), in particular its putative counterexample sequence. We pass to subsequences when needed. A positive proportion always means at least a fixed positive constant times the original edge count m.

## The one possible concentration

Along a subsequence, at most one system can have a positive proportion of its edges meeting a set of $`n^{1-c}`$ vertices for some fixed $`c>0`$. If two do, designate an endpoint in such a set in each of those systems. Give the other positions arbitrary roles and do likewise without restriction in each additional system. Colour vertices independently with the r role names and keep edges whose positions receive the specified colours. In each input we keep a positive proportion for a suitable colouring.

Pad the designated classes of the first two inputs to the same size $`O(n^{1-c})`$, using the smaller c, and map them uniformly to each other. Match their other classes uniformly on n points. The expected common count for these two is $`\gg n^c m^2/n^r`$. Each further system contributes a factor $`\gg p`$ by matching independently on n points in each class, including the class that previously used only a small subset. The expectation $`\gg n^c n^r p^k`$ exceeds h, a contradiction. Any classwise isomorphisms on the edges give genuine isomorphisms in the original hypergraphs. Padding points occur on no hits.

Since a matching of $`\lceil h\rceil`$ in every system is impossible, one system A has a cover of size $`O(h)`$ from a maximal matching. Denote the other K systems by $`R_1,\ldots,R_K`$. In any R and for any fixed c positive, the edges meeting any set of $`O(n^{1-c})`$ vertices number $`o(m)`$, uniformly. Otherwise the preceding argument applies after passing to a subsequence.

Consider two cases in A, using original degrees.

* If at least $`m/2`$ edges have an endpoint of degree at most $`m/h`$, designate one such endpoint as position 1 and keep these edges. This is the [matching case](matching.md).
* Otherwise at least $`m/2`$ edges are supported on the $`O(h)`$ vertices of degree greater than $`m/h`$. Keep these edges. This is the [switching case](switches.md).

Give all other positions arbitrary roles. Pass to partite systems of positive proportion by colouring as above. We now regard edges as tuples in the prescribed order.

## Taking limiting profiles

For an edge x and a set S of positions in one partite system H write
```math
 d_x(S)=\log_n\left(n^{|S|}\frac{\deg_H(x_S)}{|H|}\right),
```
where $`x_S`$ is its subtuple and $`|H|`$ counts edges. After passing to a subsequence we have, for each input i, a nondecreasing supermodular function $`d_i`$ on its positions with the following property. For every fixed $`\epsilon>0`$, the set of edges with
```math
 |d_x(S)-d_i(S)|\le\epsilon
 \qquad\text{for all }S
 \tag{1}
```
has positive proportion, with a constant allowed to depend on $`\epsilon`$. Here and below an input index i may denote A or any R.

To see this, sample a uniform edge and use the [conditional point probability argument](https://github.com/1337isnot1337/solved-conjectures/blob/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs/embedding.md) up to its inequality (2). For at least half the edges, the increments of $`d_x`$ are nonnegative and increasing under conditioning up to $`O(1/\log n)`$ errors. All coordinates are bounded. Repeatedly bisect a closed box of profiles in each coordinate, keeping a child box containing a fixed positive proportion of good edges on a subsequence, and take a diagonal subsequence. The nested boxes converge to the required profile. We do this for the finitely many inputs successively. Only after choosing a sufficiently small **fixed** tolerance do we restrict the systems to (1). There is no growing loss of edges in this restriction.

For the full set V of positions,
```math
 d_i(\varnothing)=0,\quad d_i(V)=\lambda,\qquad
 d_i(\{x\})=0\ \text{for every singleton in every R}.
```
Indeed a positive limiting singleton value in R forces concentration on a set of at most $`n^{1-c}`$ points by the degree sum, for some fixed c positive. In A in the matching case at least one singleton has positive limiting value. Otherwise restricting to (1) with $`\epsilon\lt\delta/2`$ gives maximum vertex degree $`O(m n^{-1+\epsilon})`$, contradicting the cover of A. In the switching case we have
```math
 d_A(S)=|S|\delta .
 \tag{2}
```
For the upper bound on (2), use the $`O(h^{r-|S|})`$ possible completions in the support. For the lower bound, a positive proportion of edges must fit on $`O(h^{|S|})`$ projected tuples, so a smaller limiting value is impossible.

## Aligning smaller common pieces

For $`1\le b\lt r`$ define
```math
 M_i(b)=\max_{|S|=b}d_i(S),\qquad
 D_b=b-\sum_i M_i(b).
```
We claim
```math
 D_b\ge\gamma_b,\quad
 \gamma_1=1-\lambda,\qquad
 \gamma_b=\min\left\{1-\lambda/b,\ 2-\frac{b\lambda}{b-1}\right\}\quad (b\ge2).
 \tag{3}
```
In the switching case we also have $`D_b\ge a`$.

Indeed, in each input project the tuples in (1) onto b positions attaining the maximum. Regard this projection as a simple b-graph. It has at least $`c_\epsilon m/n^{r-b}=n^{b-\lambda+o(1)}`$ edges for some $`c_\epsilon>0`$, by the trivial bound on completions. For b one we can just match points. For $`b\ge2`$ apply the [dense unavoidable hypergraph lower bound](https://github.com/1337isnot1337/solved-conjectures/tree/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs), trimming to a common count of the indicated order. This is in its dense range since $`0\lt\lambda\lt1`$. We obtain a common projected piece of at least $`n^{\gamma_b+o(1)}`$ edges. The maps on these projections need not preserve the b classes.

In the switching case we can alternatively take a projected matching of at least $`n^{a-\epsilon+o(1)}`$ edges in each. Indeed, the original tuples in (1) have positive proportion and their maximum vertex degree is at most $`O(m n^{-a+\epsilon})`$ by (2) and the singleton bounds in R. Greedily take disjoint edges and project them.

Each chosen projected edge in system i has at least $`|H_i| n^{-b+M_i(b)-\epsilon}`$ completions in the original partite system. These completions use only the other $`r-b`$ classes. Keeping the projected maps, align those remaining classes by independent uniform bijections after padding to n in each. For a common projection of size P, the expected count of lifted hits is at least
```math
 P n^{-(r-b)K}\prod_i \left(|H_i| n^{-b+M_i(b)-\epsilon}\right)
 \gg P n^r p^k n^{-D_b-k\epsilon}.
```
Different projected edges give different full edges and the maps are globally consistent. No expected count can exceed h. Since $`n^r p^k=n^{a+o(1)}`$ and $`h=n^{a+o(1)}`$, taking exponents and then letting $`\epsilon`$ decrease to zero proves both bounds.
