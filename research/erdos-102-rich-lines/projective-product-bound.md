# A quantitative bound for projective product representations

Erdős worker 23, 1 December 2026. Partial theorem for [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211). This extends the [affine product bound](product-entropy.md) in two respects. Three points suffice in an affine chart, and the dependence of the saving on alphabet size is sharp up to an absolute constant.

**Theorem.** There is an absolute $c>0$ with the following properties for every $K\geq 2$.

1. Any $n$-point subset of a real Cartesian product with at most $K$ values per coordinate determines at most $2K^2 n^{2-c/(1+\log K)}$ lines containing at least three points.
2. Suppose $n$ distinct points of real projective space have nonzero homogeneous representatives with at most $K$ values in each coordinate across those representatives. The number of distinct lines containing at least four of these projective points is at most $2K^4 n^{2-c/(1+2\log K)}$. This also holds for configurations projectively equivalent to these or their generic planar projections.

In particular the second bound is $o(n^2)$ whenever $\log K=o(\sqrt{\log n})$. The hypothesis allows the ambient dimension, projective chart and coordinate value sets to vary with $n$.

## A scalar information gap independent of coordinate magnitudes

Fix $0<t<1$ and a law on $W=(X,Y,Z)$, where $Y=(1-t)X+tZ$ and all three positions take values in a real alphabet of size at most $K$. Put $H=H(W)$ and let $J$ be the sum of the three pairwise mutual informations, using natural logs. We prove

```math
 J\geq \frac{10^{-6}}{2(1+\log K)} H.
```

Write $q$ for one minus the largest atom of $W$. The case $q=0$ is immediate.

**Small tail.** Suppose $0<q\leq1/64$. Every word other than a modal word differs from it in at least two coordinates, because any two evaluations determine an affine function. For at least one of the three pairs, both coordinates differ from their modal-word values with joint probability $r\geq q/3$. Under independent marginals this event has probability $z\leq q^2$. By data processing for relative entropy, the mutual information of the pair is at least $r\log(r/z)-r$ (use the binary divergence and $(1-r)\log(1-r)\geq-r$). Since $\log(1/q)\geq\log 64$, this is at least $q\log(1/q)/9$. On the other hand $H\leq q(1+\log(1/q)+2\log K)$ by conditioning off the modal word and counting at most $K^2$ words. This proves the displayed bound in this case.

**Diffuse case.** Suppose $q>1/64$ and, for contradiction, $J<10^{-6}$. Let $q_i$ be one minus the largest atom in position $i$, and choose $j$ minimizing $q_j$. Pinsker's inequality bounds the total variation distance of each pair from independent marginals by $v=\sqrt{10^{-6}/2}$. Conditional on a fixed value at position $j$, the possibilities in the other two positions form a matching, since any two positions determine the third. For either other position $i$, that matching has independent probability at most $1-q_i$ and true probability at least $1-q_j$ when using a modal value at $j$. Thus $q_i\leq q_j+v$. The union bound for the complements of the three modal marginal events gives $q\leq\sum_i q_i$ (also valid if those modes are incompatible). Hence $q_j\geq(q-2v)/3>1/512$.

Draw two independent lists, each containing $T=2048$ independent samples of $W$. At each of the three positions compare the two columns lexicographically; the sign is positive, negative or zero. The chance of a tie in any specified position is at most $(1-q_i)^T\leq e^{-4}$. If the three signs are nonzero, their sequence has at most one change. To see this, take the first row where the two sampled words differ. Their difference is an affine function evaluated at the three ordered parameters $0,t,1$. It has at most one zero. A later row may settle that zero in either direction without introducing a second change: at an interior zero the other signs are opposite, and at an endpoint zero they agree.

Let $p_{ij}$ denote the probability of strictly opposite signs in positions $i,j$. This order constraint implies

```math
 p_{12}+p_{23}\leq p_{13}+3e^{-4}.
```

Indeed without ties the left indicator sum equals the endpoint indicator. With any tie the discrepancy is at most one. For each pair replace its true distribution by independent marginal columns in both lists. These laws differ in total variation by at most $\sqrt{T\cdot10^{-6}}<1/20$, since the relative entropy for the two lists is $2T I_{ij}$. In the independent model the signs are independent and symmetric, giving probability of opposite signs between $(1-e^{-4})^2/2$ and $1/2$. It follows that $p_{12}+p_{23}\geq(1-e^{-4})^2-1/10$, whereas $p_{13}+3e^{-4}\leq1/2+1/20+3e^{-4}$. The former is larger. This proves $J\geq10^{-6}$. Since $H\leq2\log K$, the claimed information gap follows.

## Passing to all coordinates and all lines

Any two scalar positions determine the third, so $J=2\sum_i H(X_i)-3H$ where the three $X_i$ here denote the three positions. Set $b_K=10^{-6}/(2(1+\log K))$ and $\gamma=2/(3+b_K)$. The gap shows $H\leq\gamma\sum_i H(X_i)$. The conditional entropy chain rule over successive ambient coordinates, as in the [four-point proof](product-entropy.md), gives at most $m^{3\gamma}$ ordered triples of each fixed shape in any $m$-point subset.

Choose three ordered witnesses per rich line. At the first coordinate on which they differ, all three values are distinct and give at most $K^3$ possible shapes at that node. Of a node's $m$ points let $b$ lie outside its largest child. At least two witnesses are outside that child, so at most $b^2$ distinct lines are assigned to this split. Their number also is at most $K^3m^{3\gamma}$. The geometric mean is $K^{3/2}b m^a$ with $a=3\gamma/2=3/(3+b_K)$. Telescoping $a b m^a\leq m^{1+a}-\sum_i m_i^{1+a}$ over all nodes gives the bound $K^{3/2} n^{1+a}/a$. Here $1/a<2$ and $1-a=b_K/(3+b_K)\geq 10^{-7}/(1+\log K)$; take $c=10^{-7}$.

For projective points partition their chosen representatives by the index of the first nonzero coordinate. In the class with first index $i$, divide each representative by its $`i`$th coordinate. Each resulting coordinate has at most $K^2$ possible values. For any projective line containing four of the points, consider the earliest coordinate that is nonzero at any of these four. Its restriction to their two-dimensional linear span is a nonzero linear functional and can vanish on at most one projective point of the line. At least three of the four therefore belong to the same class at that earliest index. Their normalized representatives are affinely collinear there. Distinct projective lines contributing to a class give distinct affine lines. Sum the affine theorem over the classes, using $\sum_i n_i^s\leq n^s$ for $s\geq1$.

## Scale of the exponent and the open case

For the affine product $`P=\{0,\ldots,K-1\}^d`$, let $B_K$ count scalar ordered four-term arithmetic progressions, including constant ones and both orientations. Summing the $K-3|h|$ choices of start for each step with $3|h|<K$ gives $B_K=K^2/3+O(1)$. The product gives $B_K^d-K^d$ nonconstant ordered four-term progressions. Each line carries at most $K$ points, since some coordinate projects it injectively; its first and last points give at most $K^2$ ordered progressions. Thus the number of four-rich lines is at least $(B_K^d-K^d)/K^2$. Sending $d$ to infinity at fixed $K\geq4$ shows that the exponent saving in either theorem cannot exceed $2-\log B_K/\log K=(\log 3+o(1))/\log K$ as $K$ grows. The same example has homogeneous reps with a leading 1. This compares orders of dependence on $K$, not the numerical optimal constants.

For arbitrary planar sets one lacks any such bounded-alphabet projective representation. In particular, bounding the occupancy of each line in the plane does not bound the number of values taken by either affine coordinate of a given representation. A way to construct representations preserving a positive fraction of the four-rich lines, or a different argument for configurations without them, is still required.
