# Complete affine cross edges with arbitrary internal graphs

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), the sharp coefficient remains $L=0.5180287852\ldots$ when the cross edges are those of an affine polarity graph and the graphs inside both parts are arbitrary. This extends the [complete singleton support bound](complete-singleton-support.md) by allowing arbitrary internal singleton edges as well. The argument uses only the degree distribution of the cross edges.

## Model and moment bounds

Take an odd prime $q$, disjoint subsets $X,B\subseteq\mathbb F_q^\times\times\mathbb F_q$, and a fixed density lower bound $|X|+|B|\ge\delta q^2$ with $0<\delta<1$. Double each vertex of $X$ into a nonadjacent pair. Write $A$ for these copies, and keep one copy of each vertex of $B$. Between $A$ and $B$ keep both edges above every affine unit-rule edge $y+y'=xx'$, and take no other cross edges. Inside $A$ and inside $B$ allow arbitrary graphs, subject to the [paired-vertex condition](paired-vertices.md#all-remaining-quadrilaterals-have-one-matched-pair) for the designated pairs. Then the limsup of $e(G)/|V(G)|^{3/2}$ is at most $L$ along growing primes. The [partial duplication example](affine-bilinear-templates.md#attainment-and-remaining-gap) attains $L$.

Put $a=|X|/q^2$, $b=|B|/q^2$, so $a+b\le1$. As in the [affine matrix estimate](affine-full-edge-support.md#counting-witnesses-in-the-lifted-graph), the degree into $B$ on $A$ is $bq$ with a squared error sum $O(q^3)$, and the degree into $A$ on $B$ is $2aq$ with the same error estimate. The normalized cross edge count is $2ab+O(q^{-1/2})$ in units of $q^3$.

Pass to a subsequence where the upper limit is approached and $a,b$ converge. If either has limit zero, the cross edge count is $o(q^3)$ and each internal graph is quadrilateral-free. The upper coefficient is at most $1/2$, since $x^{3/2}+y^{3/2}\le(x+y)^{3/2}$ for nonnegative $x,y$. Otherwise let $a,b$ denote the positive limits. Let $v,u$ denote the limiting mean internal degrees divided by $q$ in $A,B$ respectively, on a further subsequence. Both are bounded by the quadrilateral-free estimate. The [three paired moments](mixed-codegrees.md#three-moment-bounds) give

```math
 v^2\le2a(1-b),\qquad u^2\le b(1-a),\qquad v+u\le1.
```

For the first inequality the two terms in the normalized moment for the degree into $A$ are at least $2av^2$ and $4a^2b$, and their sum is at most $4a^2$. For the second inequality the weighted degree moment into $B$ has contributions $ab^2$ and at least $bu^2$, with total at most $b^2$. For the cross moment the contributions are $2abv$ and $2abu$, with total at most $2ab$. The two internal second moments use Jensen's inequality. Replacing cross degrees by the stated constants changes these moments by $o(q^4)$ before normalization, by Cauchy–Schwarz and the $O(q^3)$ squared error.

Set $s=2a+b$ and $r=b/s$. Let $E$ denote the limit of $e(G)/q^3$. The expression to bound is $(2av+4ab+bu)/(2s^{3/2})=E/s^{3/2}$.

## Optimizing the moments

**Small total order, $s\le31/40$.** Set $p=1-r$. The two individual moment bounds give

```math
 \frac{2E}{s^{3/2}}\le
 F(r,s)=p^{3/2}\sqrt{1-rs}+r^{3/2}\sqrt{1-ps/2}+2pr\sqrt{s}.
```

At fixed $r$, this increases with $s$ for $0<s\le1$. For $0<r<1$, its derivative divided by $pr$ is

```math
 \frac{1}{\sqrt{s}}-\frac{\sqrt p}{2\sqrt{1-rs}}
 -\frac{\sqrt r}{4\sqrt{1-ps/2}}\ge1-\frac12-\frac14.
```

The cases $r=0,1$ give $F=1$. At $s=31/40$, the following exact certificate bounds $F$ by $5179/5000$. Set

```math
 U=p^3(1-rs),\quad V=r^3(1-ps/2),\quad
 D=\frac{5179}{5000}-2pr\frac{88035}{100000},\quad
 R=D^2-U-V,\quad P=R^2-4UV.
```

Here $88035/100000>\sqrt{s}$. Expand each polynomial on the four intervals $[i/4,(i+1)/4]$ for $0\le i\le3$. Across these intervals the minimum Bernstein coefficients of $D,R,P$ in their respective degrees are

| Polynomial | Degree | Minimum coefficient |
| --- | --- | --- |
| $D$ | 2 | $953/1600$ |
| $R$ | 4 | $22653503/400000000$ |
| $P$ | 8 | $712606420139/4587520000000000$ |

These use the [power-to-Bernstein formula](mixed-codegrees.md#exact-polynomial-bound). All three polynomials are positive on $[0,1]$. Squaring twice gives $\sqrt U+\sqrt V\le D$, as desired.

**Larger order, $s\ge31/40$, and $2a\ge b$.** Use $u\le1-v$ and the arithmetic–geometric mean bound $v\le(2a+1-b)/2$. Then

```math
 2E\le(2a-b)v+4ab+b\le(s^2+s)/2.
```

If $r\le11/29$, use the [paired-codegree bound on this interval](affine-coordinate-masks.md#optimizing-with-the-deletion-bound), which is at most $\sqrt{1073/4000}$ in the limit. If $r\ge11/29$, then $b\le2-s$ implies $s\le29/20$. The function $(s+1)/(4\sqrt{s})$ is bounded by its endpoint values on $[31/40,29/20]$, both strictly below $5179/10000$.

**Larger order, $s\ge31/40$, and $2a\le b$.** Use $v\le1-u$ and $u\le(b+1-a)/2$. Now

```math
 2E\le(b-2a)u+4ab+2a\le(s^2+2s+3bs-2b^2)/4.
```

For $31/40\le s\le8/7$, the quadratic in $b$ is maximized at $b=3s/4$. Thus the coefficient is at most $(17s+16)/(64\sqrt{s})$, bounded by its endpoint values on the stated interval and again strictly below $5179/10000$. For $s\ge8/7$, one has $b\le2-s\le3s/4$, so the quadratic is maximized on the allowable range at $b=2-s$. Substituting and writing $\lambda=s-1$ yields

```math
 \frac{E}{s^{3/2}}\le\frac{1+2\lambda-\lambda^2}{2(1+\lambda)^{3/2}}\le L.
```

The last maximum is the [partial duplication calculation](affine-bilinear-templates.md#optimizing-the-edge-count). The rational comparisons $\max((5179/10000)^2,1073/4000)<2209/8232\le L^2$ also follow by evaluating there at $\lambda=1/6$. This proves sharpness for the stated cross-edge model. When a positive fraction of cross edges may be omitted, the two cross-degree vectors need no longer concentrate around their maxima, and the mixed moment does not directly give $v+u\le1$.
