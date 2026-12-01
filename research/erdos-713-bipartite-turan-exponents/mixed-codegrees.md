# Mixed codegrees in the paired-vertex reduction

**Partial result toward Erdős #713.** Let $H$ be the [mixed quadrilateral chain](mixed-side-counterexample.md). The [paired-vertex reduction](paired-vertices.md) and all three types of degree moments give

```math
 \mathrm{ex}(n;H)\le \sqrt{\frac{11}{40}}\,n^{3/2}+O(n).
```

The upper coefficient is about $0.52440$, compared with the construction's lower coefficient about $0.51803$. A rational degree profile below shows that the three aggregate moment bounds by themselves cannot establish that the construction is optimal. A proof of convergence also remains open.

## Three moment bounds

Apply the paired-vertex reduction at cost $O(n)$ edges. Write $A$ for the paired vertices, $B$ for the singleton vertices, and $a,b$ for their sizes. For each vertex $v$, let $d_A(v),d_B(v)$ be its numbers of neighbors in the two sets. Define $w(v)=1/2$ on $A$ and $w(v)=1$ on $B$. The [coupled degree count](coupled-degree-count.md) proved

```math
 \sum_v d_A(v)^2\le a^2+O(n^{3/2}),\qquad
 \sum_v w(v)d_B(v)^2\le b^2+O(n^{3/2}).
```

The errors come from linear degree sums, already bounded in that count. For a vertex in $A$ and a vertex in $B$, the codegree is at most one. Otherwise those vertices would be opposite in a quadrilateral, although the opposite pairs in any quadrilateral are respectively two paired vertices and two singleton vertices. Hence

```math
 \sum_v d_A(v)d_B(v)\le ab.
```

Put $p=a/n$, $q=b/n$, and $k=(15-9q)/20$. In particular $3/10\le k\le3/4$. The three moment bounds yield

```math
 \sum_v(d_A(v)+k d_B(v))^2+\sum_{v\in B}k^2 d_B(v)^2
 \le a^2+2kab+2k^2b^2+O(n^{3/2}).
```

Write $\gamma=2-k$. The sum of $d_A+k d_B$ on $A$ and of $\gamma d_A+d_B$ on $B$ counts each graph edge twice. Indeed the two cross coefficients are $k$ and $\gamma$, adding to two. At a vertex of $B$ rewrite its summand as

```math
 \gamma(d_A+k d_B)+(1/k-\gamma)k d_B.
```

Cauchy–Schwarz over all these summands proves

```math
 (2e(G))^2\le n^3 F(q)+O(n^{5/2}),\qquad
 F(q)=\big(p+q[(2-k)^2+(1/k-2+k)^2]\big)
       (p^2+2kpq+2k^2q^2).
```

The square-root error is $O(n)$, uniformly in $p,q$, since $F$ is bounded away from zero on $[0,1]$.

## Exact polynomial bound

For $P(q)=k^2(11/10-F(q))$, the power coefficients multiplied by $16{,}000{,}000$ are, in increasing degree,

```text
900000, -1705000, -4538500, 13649375, -10631250,
3922425, -4957200, 4625505, -590490, -531441
```

For each interval $[l,u]$ below write $P(l+(u-l)x)=\sum_j c_j x^j$. Its degree-nine Bernstein coefficients are

```math
 b_i=\sum_{j=0}^i c_j\frac{\binom i j}{\binom 9 j},\qquad 0\le i\le9.
```

This follows by expanding $x^j$ in the basis $\binom9i x^i(1-x)^{9-i}$. The minimum coefficient on each interval is positive.

| Interval | Minimum coefficient |
| --- | --- |
| $[0,1/2]$ | $16642799/8192000000$ |
| $[1/2,5/8]$ | $7005551/171798691840$ |
| $[5/8,3/4]$ | $9632835/137438953472$ |
| $[3/4,1]$ | $7818773397/4194304000000$ |

The Bernstein basis is nonnegative on $[0,1]$, so $F(q)\le 11/10$ everywhere. The restored edges cost $O(n)$ and the stated bound follows.

## A limitation of the moment bounds

Consider hypothetical normalized degrees $(d_A,d_B)/\sqrt n$ constant in each class. Give $A$ fraction $3/8$ and degree vector $(7/50,23/30)$, and give $B$ fraction $5/8$ and vector $(23/50,2/3)$. The cross degree totals agree, since $(3/8)(23/30)=(5/8)(23/50)$. The gaps between the three normalized moment bounds and the profile moments, in the order $AA,BB,AB$, are $41/40000$, $19/7200$, and $59/24000$. Yet its formal edge coefficient is $1253/2400$, about $0.52208$. This is a feasible profile for the degree inequalities. It makes no claim that a graph realizes the profile. To close the gap one must use additional structure or construct more edges than the current lower bound.
