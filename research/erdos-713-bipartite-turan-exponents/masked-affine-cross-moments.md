# Degree constraints for affine cross edges with deletions

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), the [complete affine cross-edge result](complete-affine-cross-edges.md) reduces the constant to three degree moments. This note allows arbitrary deletions of individual cross edges, including deletion at just one copy of a pair. Both internal graphs remain arbitrary. Subset codegree counts and the shared distribution of the missing edges give an explicit upper optimization for this larger model.

## Setup and limiting variables

Use the affine plane and the designated pairs of the [complete cross model](complete-affine-cross-edges.md#model-and-moment-bounds), and retain any subset of the available cross edges. Work along a sequence approaching the limsup of the edge coefficient. On a subsequence write $a,b$ for the limits of the fractions $|X|/q^2,|B|/q^2$. Then $a+b\le1$ and $2a+b$ is bounded below by the density hypothesis. The case $ab=0$ has coefficient at most $1/2$ by the internal quadrilateral-free bounds. Below take $a,b>0$. As before, $A$ is the set of physical paired vertices.

Sample a vertex uniformly on each side. On $A$, let $(V,X_1)$ be a limiting joint distribution of its internal degree divided by $q$ and its cross degree divided by $bq$. On $B$, let $(U,Y_1)$ be the corresponding limiting degrees with the cross degree divided by $2aq$. A cross degree cannot exceed the degree available from the unit rule. That available degree is $bq$ on $A$ and $2aq$ on $B$ up to an $O(q^3)$ squared error sum, by the [affine matrix estimate](affine-full-edge-support.md#counting-witnesses-in-the-lifted-graph). Thus $0\le X_1,Y_1\le1$ in the limit. Tightness follows from the bounded normalized second moments. First moments and products of an internal degree with a cross fraction converge along a subsequence, by bounded second moments of the internal degrees and the vanishing squared error of clipping each cross fraction to $[0,1]$.

Let $d$ be the limiting fraction of available physical cross edges deleted. Then $\mathbb E X_1=\mathbb E Y_1=1-d$. For $d>0$ define

```math
 \xi=\frac{\mathbb E(1-X_1)^2}{d},\qquad
 \eta=\frac{\mathbb E(1-Y_1)^2}{d}.
```

Both lie in $[d,1]$ by Jensen's inequality and the bounds on $X_1,Y_1$.

## One variance budget for both endpoints

Sample a uniformly random available physical cross edge, with endpoints $(v,w)\in A\times B$. The marginal distributions converge to uniform vertex sampling on each side in total variation, because the available degrees concentrate. Moreover the covariance of any bounded endpoint functions tends to zero, uniformly when the bounds on the functions are fixed. For this, the available cross matrix is the corresponding affine submatrix with the rows on $A$ duplicated. Its constant part has every entry $1/q$ and the residual has norm $O(\sqrt q)$. Testing against bounded functions with norms $O(q)$ and dividing by the number of available edges gives an $O(q^{-1/2})$ error.

Let $D$ be the indicator that the sampled edge is deleted. The random variables $F_A=\mathbb E[D\mid v]$ and $F_B=\mathbb E[D\mid w]$ are the fractions of available edges lost at the endpoints. They differ in mean square from $1-X_1$ and $1-Y_1$ by a vanishing error, using the available degree estimates before taking limits. Expand the nonnegative square obtained by subtracting both centered conditional expectations from $D-\mathbb E D$. It gives

```math
 \mathop{\rm Var} F_A+\mathop{\rm Var} F_B
 \le \mathop{\rm Var} D+2\mathop{\rm Cov}(F_A,F_B).
```

The covariance is negligible by the affine mixing estimate, so the limiting variance budget is

```math
 \xi+\eta\le1+d.
```

This budget excludes assigning almost all deletions to small disjoint sets of whole rows and whole columns simultaneously.

## Subset moments give degree caps

For any subset $S$ of physical paired vertices, count pairs in $S$ with a common neighbor, as in the [paired moments](mixed-codegrees.md#three-moment-bounds). Any pair other than partners has at most one common neighbor. The total contribution of partner pairs is $O(q^3)$, bounded by the degree sum. This gives $\sum_v\deg_S(v)^2\le |S|^2+O(q^3)$ uniformly in $S$. If $S$ has positive density and conditional mean normalized degrees $(\bar V_S,b\bar X_S)$, Jensen's inequality applied separately to the two parts gives

```math
 \frac{\bar V_S^2}{2a}+b\bar X_S^2\le1+o(1).
```

Apply the same argument to $T\subseteq B$, using weight $1/2$ at a paired common neighbor and one at a singleton common neighbor. For mean normalized degrees $(\bar U_T,2a\bar Y_T)$ the bound is $\bar U_T^2/b+a\bar Y_T^2\le1+o(1)$. The weights are valid since any two singleton endpoints with multiple common neighbors have exactly two, forming one designated pair.

In particular, in each limiting distribution the degree vector lies almost surely in its corresponding ellipse. Otherwise a sufficiently small box in the open complement would contain a positive fraction of the vertices, and the means over those vertices would violate the subset bound. The two pointwise bounds are

```math
 V\le\sqrt{2a(1-bX_1^2)},\qquad
 U\le\sqrt{b(1-aY_1^2)}.
```

## An upper optimization

Put $v=\mathbb E V$, $u=\mathbb E U$. The global paired moments and Jensen's inequality give

```math
 v\le \sqrt{2a(1-b(1-2d+d\eta))},\qquad
 u\le \sqrt{b(1-a(1-2d+d\xi))},\qquad
 \mathbb E[VX_1]+\mathbb E[UY_1]\le1.
```

The mixed inequality follows because a cross pair of endpoints has codegree at most one. To make it a bound on $v+u$, apply the pointwise caps with the weighted vertex distributions proportional to $1-X_1$ and $1-Y_1$. The square-root functions in the caps are concave in the cross fraction. Under the weighted distributions the cross means are $1-\xi$ and $1-\eta$. Hence

```math
 v+u\le 1+d\left(\sqrt{2a(1-b(1-\xi)^2)}+
                        \sqrt{b(1-a(1-\eta)^2)}\right).
```

The limiting edge coefficient is

```math
 \frac{av+bu/2+2ab(1-d)}{(2a+b)^{3/2}}.
```

The inequalities above reduce the upper bound to optimizing this expression over $a,b\ge0$, $a+b\le1$, $0\le d\le1$, $d\le\xi,\eta\le1$, $\xi+\eta\le1+d$, and nonnegative $v,u$ with their two individual caps and sum cap. Optimizing the last two variables is a two-variable linear program. For $d=0$ the parameters $\xi,\eta$ can be ignored, and the optimization is the [complete affine case](complete-affine-cross-edges.md#optimizing-the-moments).

There are two ranges where the previous estimates already suffice. Write $s=2a+b$ and $r=b/s$. If $r\le11/29$, the [restricted paired-codegree bound](affine-coordinate-masks.md#optimizing-with-the-deletion-bound) is strictly below $L$. If $s(1-d)^2\le31/40$, one can drop the mixed moment and use $\mathbb E X_1^2,\mathbb E Y_1^2\ge(1-d)^2$. In the normalization by $s^{3/2}$ this gives exactly the function $F(r,s(1-d)^2)/2$ from the [small-order complete cross bound](complete-affine-cross-edges.md#optimizing-the-moments), again strictly below $L$.

A separate consequence is the upper coefficient $L$ along any sequence with $d\to0$. The limits then have $X_1=Y_1=1$, so the complete-cross moment calculation applies even with arbitrary missing edges of lower order. The maximum for general $d>0$ still needs a proof. A numerical grid of the upper optimization approached $L$ only at $d=0$ in the tested ranges.
