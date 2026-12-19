# A simultaneous moment law for the Boros–Moll shift

This is a reduction for [Sokal's P1.6](README.md#full-target-and-sources) and an obstruction to a possible positivity argument. The [lower](lower-half.md) and [upper](upper-half.md) results leave a transition about the midpoint. The representation here is exact in that transition too, but does not establish its sign.

## A single random line

There are random variables $U,V$ supported in $[0,4]$ such that, as a polynomial identity for every $n\ge0$,

```math
 B_n(x)=\mathbb E(U+xV)^n.
```

In particular the **same** law works for every shift and every degree.

Let $T$ have density $1/(2\sqrt{1-t})$ on $0\lt t\lt1$. Independently choose $S$ in $[0,1]$ with moments

```math
 s_n=\prod_{j=1}^n\left(1-\frac1{16j^2}\right)
 =\frac{(3/2)_{2n}}{4^n(n!)^2},
 \qquad U=16ST(1-T),\qquad V=4ST^2.
```

Here $`(z)_k`$ is the rising factorial. For existence put $s_\infty=\lim s_n\gt0$.

For each $j$ take an independent count $K_j$ with probabilities

```math
 \Pr(K_j=r)=(1-q_j)q_j^r,\qquad q_j=1/(16j^2),\qquad r\ge0.
```

Take $L_j$ to be the sum of $K_j$ independent positive variables of density $j^2t e^{-jt}$, all draws independent of the counts. Only finitely many counts are nonzero almost surely. Then $S=\exp(-\sum L_j)$ has mass $s_\infty$ at one, and by dominated convergence

```math
 \mathbb E S^n
 =\prod_{j\ge1}\frac{1-q_j}{1-q_j j^2/(n+j)^2}
 =\frac{s_\infty}{\prod_{j\ge1}(1-q_{j+n})}=s_n.
```

For $a+b=n$, the beta integral gives

```math
 \begin{aligned}
 \binom nb \mathbb E U^a V^b
 &=\binom nb 4^{n+a}s_n
   \frac{(n+b)!\,(1/2)_a}{(3/2)_{2n}}
 \\ &=\binom{2a}a\binom{n+b}b .
 \end{aligned}
```

This proves the simultaneous representation. In particular, both marginals are the arcsine law on $[0,4]$, by their central binomial moments and polynomial approximation.

## Conditional moments

Put $W=1-U/4$. For every nonnegative integer $b$ one has

```math
 \mathbb E[V^b\mid U]
 =\sum_{j=0}^b \frac{4^j}{(2j)!}
   \left(\frac{b!}{(b-j)!}\right)^2 W^j.
```

Indeed, integrate both sides against $U^a$ and divide by $\mathbb E U^a$. By the mixed moments the left side gives $(a+b+1)_b/(a+1)_b$. On the right the arcsine law replaces $W^j$ by $(1/2)_j/(a+1)_j$. The resulting sum equals

```math
 \sum_{j=0}^b\frac{\binom bj^2}{\binom{a+j}j}
 =\frac{\sum_{j=0}^b\binom bj\binom{a+b}{b-j}}{\binom{a+b}b}
 =\frac{\binom{a+2b}b}{\binom{a+b}b}.
```

This is exactly the required ratio, and polynomials determine finite measures on the interval.

## An obstruction after ordering or tilting

Set $X(y)=U+V+yV$. For the minors with row and column lists $(0,1)$ and $(b,b+1)$, respectively, the determinant is

```math
 \frac12\mathbb E\left[
    X_1(y)^bX_2(y)^b\big(X_1(y)-X_2(y)\big)^2
 \right]
```

with two independent draws. The analogous general integral uses the two alternants. One might hope to separate powers of $y$ from the two factors before averaging, proving a sign for each piece. This already fails in the displayed example.

Under the probability tilted by $V^b$, write $\mathbb E_b$ for expectation. The mixed moments give

```math
 \mathbb E_b V=4-\frac{2}{b+1},
 \qquad
 \mathbb E_b U=\frac{2(2b+1)}{(b+1)^2},
 \qquad
 \mathbb E_b X(0)=4+\frac{2b}{(b+1)^2}.
```

The last expression is strictly decreasing on the integers $b\ge1$. Thus

```math
 \mathop{\mathrm{Cov}}_b(X(0),V)
 =\mathbb E_b V\left(\mathbb E_{b+1}X(0)-\mathbb E_b X(0)\right)\lt0 .
```

Taking the top powers from both $`b`$th powers and the linear term from the squared difference gives $2(\mathbb E V^b)^2$ times this negative covariance. In particular the sample intercepts and slopes cannot almost surely have a common ordering. This leaves a genuine cancellation to handle. The full coefficient of degree $2b+1$ also receives the quadratic term of the squared difference multiplied by the degree $2b-1$ term of the product. The calculation gives no negative coefficient of the original minor.
