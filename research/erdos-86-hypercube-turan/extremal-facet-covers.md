# Minimum covers in extremal facet pairs

A coordinate split gives an exact constraint on maximum-edge square-free cube graphs. It also gives a version of the remaining half-density question in terms of empty squares in minimum covers. The common-facet matching reduction and the signed-degree identity are known. The observations below concern optimizing the empty squares or the signed square defect at fixed edge count. [Common-matching reduction](https://github.com/lefttosolve2/open-math-agents/pull/6339) · [Zhou et al., Lemma 2.4](https://arxiv.org/abs/2611.27284v2)

## Vertical slots and minimum covers

Fix a split direction $i$ of $Q_n$. Identify its two facets with $Q_m$, where $m=n-1$. Write $H_0,H_1$ for the retained facet graphs, $I$ for their common retained edges, and $J$ for the edges absent from both. The vertical slots are indexed by the common vertex set of the facets. Two slots joined in $I$ cannot both be retained, because they would complete a square through direction $i$. This is the only additional square condition once the facet graphs are fixed.

Thus the absent vertical slots form a vertex cover $C$ of $I$. In a maximum-edge graph, $C$ must have minimum cardinality. By König's theorem there is a matching of size $\lvert C\rvert$ in $I$. Each of its edges meets exactly one member of $C$, and all of $C$ is met. An edge meeting two members would force a different matched edge to have no covered endpoint or would exceed the size of $C$. Equivalently, in every direction one can injectively match each absent edge to a parallel retained edge, through a square whose two side edges are retained.

## Two ways to optimize tied covers

Among maximum-edge square-free graphs choose one minimizing its number $a_0$ of empty squares. Changing the vertical slots in direction $i$ affects only squares containing $i$. An empty square through this direction corresponds exactly to an edge of $J$ with both ends in $C$. Therefore this graph realizes, in every direction, the value
```math
b_i=\min\{e(J[C]): C\text{ is a minimum vertex cover of }I\}.
```
In particular $\sum_i b_i=2a_0$. This is a simultaneous constraint on a global optimizer despite the fact that the facets in different directions are coupled.

Let $p$ be the optimal density and let $a_{\parallel}$ count squares with exactly two opposite retained edges. The signed-degree identity gives
```math
\frac1{2^n}\sum_x (2d_H(x)-n)^2
=n+\frac8{2^n}(a_0-a_{\parallel}).
```
Jensen's inequality and $a_{\parallel}\ge0$ imply
```math
\frac1n\sum_i\frac{b_i}{(n-1)2^{n-2}}
\ge \frac{n(2p-1)^2-1}{n-1}.
```
Consequently, proving that the left-hand side tends to zero for these extremal graphs would settle the full asymptotic conjecture. Any fixed positive density excess requires a positive average forced-empty fraction, even after optimizing the vertical cover in each direction.

A different secondary objective is the signed defect $a_0-a_{\parallel}$. At fixed edge count it is equivalent to the sum of squared degrees. Choose a maximum-edge graph minimizing the signed defect instead. For each direction $i$ its portion of the signed defect is minimized by the actual cover among all minimum covers, and that portion equals
```math
\lvert I\rvert-\lvert J\rvert
+\sum_{x\in C}\bigl(m-d_{H_0}(x)-d_{H_1}(x)\bigr).
```
Indeed, for a base edge of $J$ the contribution is one when both slots are absent, minus one when both are retained, and zero otherwise. This is the sum of the two cover indicators minus one. For an edge of $I$ a negative contribution occurs when both slots are absent, and the cover property again gives a linear expression. Edges in exactly one facet contribute zero. Finally, the difference of common-absent and common-present degrees is $m-d_{H_0}-d_{H_1}$.

This objective is a linear weighted minimum-cover problem with cardinality optimized first. Taking an entire parity class as the cover always gives signed defect zero for that direction. A minimum cover can be smaller than a parity class, so this observation alone gives no upper bound on the defect at fixed optimal edge count.

## Inclusion-maximal facets can force an empty square

A minimum cover of $I$ need not be independent in $J$ even when both facets are inclusion-maximal square-free graphs. In $Q_3$, label vertices by the integers $0$ through $7$ in binary order. Obtain $H_0$ by omitting
```math
02,\ 13,\ 45,\ 67
```
and $H_1$ by omitting
```math
04,\ 15,\ 23,\ 67.
```
Each of the six coordinate squares has an omitted edge in each facet. For the omissions of $H_0$ in order, squares with exactly that one omission have vertex lists $0246$, $1357$, $0145$, $2367$. For $H_1$ in order the witness lists are $0246$, $1357$, $0123$, $4567$. Thus each omitted edge individually cannot be added.

The common graph is the edge $01$ and two stars with centers $6$ and $7$, whose leaf pairs are $2,4$ and $3,5$. Every minimum cover contains both centers and one endpoint of $01$. The edge $67$ lies in $J$, so all such covers force its empty square. This example separates inclusion maximality from the stronger control needed for near-optimal facet pairs in growing dimensions.
