# Complete affine singleton support with unrestricted paired edges

**Partial result toward Erdős #713.** The [mixed-side quadrilateral chain](mixed-side-counterexample.md) gives a sharp affine obstruction complementary to the [two-support result](affine-full-edge-support.md). Here the edges between paired vertices are arbitrary. The hypothesis is that all affine unit-rule edges available at singleton vertices are retained.

Take growing odd prime fields $\mathbb F_q$ and disjoint sets $X,B\subseteq\mathbb F_q^\times\times\mathbb F_q$, with $|X|+|B|\ge\delta q^2$ for a fixed $0<\delta<1$. Use two nonadjacent copies of every vertex in $X$ and one copy of every vertex in $B$. The edges within $B$ are exactly the edges of $y+y'=xx'$ between distinct vertices. Between the parts keep both copies of every such edge. Let the edges on the paired part be arbitrary, subject to the [paired-vertex condition](paired-vertices.md#all-remaining-quadrilaterals-have-one-matched-pair) on the resulting graph. Then the limsup of $e(G)/n^{3/2}$ is at most $L=0.5180287852\ldots$, attained by [partial duplication](affine-bilinear-templates.md#attainment-and-remaining-gap).

Write $A$ for the physical paired vertices, $a=|X|/q^2$, $b=|B|/q^2$, $n=(2a+b)q^2$. The unit-rule matrix on the full affine plane has row sum $q$ and norm at most $\sqrt q$ on the orthogonal complement of constants, by [squaring it](affine-full-edge-support.md#counting-witnesses-in-the-lifted-graph). In particular, the unit-rule degree into $B$ differs from $bq$ by a vector of squared norm at most $q|B|$ on the plane, before discarding loops. The analogous bound holds for the degree into $X$. Passing to the doubled graph and removing loops preserves the $O(q^3)$ squared error. The singleton internal and mixed edge counts, divided by $q^3$, are $b^2/2+O(q^{-1/2})$ and $2ab+O(q^{-1/2})$.

## A majority of singleton neighbors

Suppose $b>51/100$. The degree estimate implies that all but $O(q)$ affine vertices have unit-rule degree into $B$ greater than $(1/2+1/200)q$. Edges in the physical subgraph on $A$ incident to these exceptional vertices cost $O(q^2)$. Indeed this subgraph is quadrilateral-free, since both singleton vertices are required in every quadrilateral. Between a set of $m=O(q)$ exceptional copies and its complement of size $N=O(q^2)$, counting pairs of exceptional neighbors gives the edge bound $N+m\sqrt{N}$. The edges within the exceptional set cost at most $O(q^2)$ as well. Edges on $A$ between vertices with equal first coordinate cost $O(q^{5/2})$, since each of the $q-1$ coordinate classes contains at most $2q$ vertices and its induced subgraph is quadrilateral-free.

Consider a remaining paired edge between copies of $(x,y)$ and $(z,w)$, with $x\ne z$, that does not satisfy the unit rule. Put $c=(y+w)/(xz)$, so $c\ne1$. The first coordinates $k,l$ of potential singleton neighbors on the $z$ and $x$ sides form a mixed quadrilateral with unit rules on the other edges exactly when

```math
 l=z\frac{k-cx}{k-x}.
```

This follows from the [same witness equations](affine-full-edge-support.md#counting-witnesses-in-the-lifted-graph), which also hold for $c=0$. For each first coordinate there is a unique potential singleton neighbor of the specified endpoint. The map from $k$ to $l$ is a bijection of the projective line. Both endpoints have more than $(1/2+1/200)q$ singleton neighbors, so more than $q/100-1$ of the first-coordinate pairs under this bijection give two vertices in $B$. Excluding equalities among $k,l,x,z$ removes at most a bounded number, since the map has nonzero determinant and $k=l$ gives a quadratic. The witness therefore yields a forbidden quadrilateral for large $q$. Hence after $o(q^3)$ edge deletions every paired edge lies on the unit support.

As in the [two-support argument](affine-full-edge-support.md#support-and-statement), we may also delete $O(n)$ edges to make each paired block a matching. The resulting graph has edge count at most $(a^2+2ab+b^2/2)q^3+o(q^3)$ by the spectral estimate. Since $a+b\le1$, the [partial duplication optimization](affine-bilinear-templates.md#optimizing-the-edge-count) gives the bound $L$.

## The remaining singleton densities

For the leading bound take any subsequence on which $a,b$ converge. If either limit is zero, the leading upper coefficient is at most $1/2$. The contribution of the vanishing part follows from the estimates on singleton and mixed edges and from the quadrilateral-free bound on $A$. Otherwise use $a,b$ to denote the positive limits. Write $v$ for a subsequential limit of the mean degree within $A$ divided by $q$, taking a further subsequence if needed. This is bounded by the quadrilateral-free estimate on $A$.

In the [paired degree moments](mixed-codegrees.md#three-moment-bounds), the squared norm estimates allow us to replace the degree into $B$ on either part by $bq$, and the degree into $A$ on $B$ by $2aq$, with $o(q^4)$ total error. In detail, the degree error vectors have norm $O(q^{3/2})$. The degree vectors have norm $O(q^2)$ by the paired moment bounds, so Cauchy–Schwarz controls the change in each product. The two moments involving the degree into $A$ give

```math
 2av^2+4a^2b\le4a^2,\qquad
 2abv+2ab^2\le2ab.
```

The first uses Jensen's inequality for the squared degrees within $A$. Thus $v\le\min(\sqrt{2a(1-b)},1-b)$, and the normalized edge count $E=\lim e(G)/q^3$ satisfies

```math
 2E\le2a\min(\sqrt{2a(1-b)},1-b)+4ab+b^2.
```

Set $s=2a+b$. If $s\ge1$, substitute $v\le1-b$ to get $2E\le s+b(s-1)$. Since $s/(\sqrt s+1)\ge1/2$, for $b\le51/100$ this gives $2E\le s^{3/2}+(s-1)/100$ and coefficient at most $101/200$.

If $s\le1$, put $u=b/s$. The bound with $v\le\sqrt{2a(1-b)}$ gives

```math
 \frac{2E}{s^{3/2}}
 \le (1-u)^{3/2}\sqrt{1-su}+\sqrt{s}(2u-u^2).
```

For fixed $u$ the right side increases with $s\le1$. In the derivative, the magnitude of the negative term is at most $u(1-u)/2$ and the positive term is at least $u(2-u)/2$. The endpoint cases $u=0,1$ also follow directly. Its value at $s=1$ is one. This proves the upper bound in the remaining range. The unrestricted paired-edge argument uses the complete singleton support to form its closing edge and both cross edges.
