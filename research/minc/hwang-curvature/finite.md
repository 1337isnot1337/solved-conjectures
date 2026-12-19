# A finite bound from a random matching size

Let $A$ be doubly stochastic of order $n\ge2$. Put $J_{ij}=1/n$, $b=\sum a_{ij}^2$, $`p(t)=\mathop{\mathrm{per}}((1-t)J+tA)`$.

**Theorem.** If $p''(1/2)\le0$, then $b\lt34$. More precisely the matching law below satisfies $\mathbb E K-n/2\lt 8/5$ and $b\le24 n\delta$, where $\delta$ is the *ordinary* matching excess fraction at activity two. In particular all orders with $b\ge34$ have strictly positive midpoint curvature.

The proof uses the weighted [Heilmann–Lieb theorem](https://doi.org/10.1007/BF01877590), the [matching integral](../weighted-matching/unbounded_weighted_chord.md) and the [log-convexity theorem](matching.md) for the ordinary matching model. We keep the finite factorial factor by using a random activity.

## Two matching laws

Write $\sigma_k(A)$ for the total weight of size-$`k`$ matchings on the matrix. By real-rootedness,

```math
 R(z)=\sum_{k=0}^n\sigma_k(A)z^k=\prod_{i=1}^n(1+z\lambda_i),\qquad \lambda_i\gt0.
```

The constant term is one and the top coefficient is positive by the existence of a perfect matching. For $y\gt0$ set

```math
 a_i(y)=\frac{y}{y+\lambda_i},\quad m(y)=\frac1n\sum_i a_i(y),\quad
 h(y)=\frac1n\sum_i a_i(y)(1-a_i(y)).
```

Under the ordinary matching law proportional to $y^{-k}\sigma_k(A)$ the mean size is $n(1-m(y))$ and the variance is $nh(y)$, by differentiating the product. Use $h_0=h(1/2)$ and $\delta=1/2-m(1/2)$. By (2) of [the matching proof](matching.md),

```math
 \frac14\ge h_0\ge\frac16-\frac{\delta}{9}.
 \tag{1}
```

Also $n\delta\ge b/24$. Indeed the function $F_A(t)=e^{nt}(1-t)^{2n}R(t/(1-t)^2)$ has convex logarithm on $[0,1/2]$ with value zero at the origin for that logarithm. Its logarithmic derivative at $1/2$ equals $6n\delta$. By the [Poisson lower bound](../weighted-matching/eventual_weighted_chord.md#the-poisson-matching-function) applied to $A/2$,

```math
 6n\delta\ge2\log F_A(1/2)\ge
 2\sum_{ij}\left[\frac{a_{ij}}2+
 (1-a_{ij}/2)\log(1-a_{ij}/2)\right]\ge b/4 ,
```

where the last inequality follows from the power series.

In the finite permanent expansion

```math
 p(t)=\sum_k \sigma_k(A)(n-k)!\,n^{k-n}t^k(1-t)^{n-k},
```

normalize the summands at $1/2$ to give the law of $K$. Twice differentiating yields $p''(1/2)/p(1/2)=4(\mathbb E(2K-n)^2-n)$. Thus, writing $r=\mathbb E K-n/2$, under the hypothesis

```math
 \mathop{\mathrm{Var}}K+r^2\le n/4 .
 \tag{2}
```

Conditionally on $K=k$, let $Y$ have gamma density proportional to $y^{n-k}e^{-ny}$ on the positive half-line. Cancelling the factorial against the normalizer gives marginal density

```math
 f(y)=C e^{-ny}\prod_{i=1}^n(y+\lambda_i).
```

The elementary conditional moments give

```math
 u:=\mathbb E Y=\frac12+\frac{1-r}{n},\qquad
 n\mathop{\mathrm{Var}}Y=u+\mathop{\mathrm{Var}}K/n,\qquad
 n\mathbb E(Y-1/2)^2\le\frac34+\frac{2-3r}{n}.
 \tag{3}
```

## Two integrations by parts

Put $g(y)=m(y)-y$. We have $(yf)'=(1+ng)f$, so $\mathbb E g(Y)=-1/n$. Since $g$ is concave and $g'(1/2)=2h_0-1$, its tangent gives

```math
 n\delta\le 2h_0+(1-2h_0)r . \tag{4}
```

For $W=1+n g(Y)$, integration against $Y$ and $W$ gives

```math
 \mathbb E[YW]=-u,\qquad \mathbb E W^2=-n\mathbb E[Yg'(Y)]
 =n(u-\bar h),\qquad \bar h=\mathbb E h(Y).
```

All boundary terms vanish by the factor $y$ at zero and exponential decay. The covariance is nonzero, so $u\gt\bar h$. Cauchy–Schwarz and (3) yield

```math
 \frac{\mathop{\mathrm{Var}}K}{n}\ge
 \frac{u\bar h}{u-\bar h}
 \ge\frac14-\frac{u-1/2}{4}+\frac94(\bar h-1/6).
 \tag{5}
```

The last inequality is the supporting plane at $(1/2,1/6)$, or equivalently the nonnegativity of $(u-3\bar h)^2/(4(u-\bar h))$.

## Uniform control of the activity error

For $a=a_i(1/2)$ and $s=2y-1\gt-1$,

```math
 a_i(y)(1-a_i(y))
 \ge a(1-a)[1+(1-2a)s]-2a^2(1-a)s^2.
```

Indeed $a_i(y)-a=a(1-a)s/(1+as)$. The coefficient subtracted times $s^2$ after the linear part is
$(1-2a)a^2(1-a)q+a^2(1-a)^2 q^2$ with $q=1/(1+as)$. This convex quadratic is bounded by its maximum at the ends $0,1/(1-a)$, giving the display. By elementary differentiation $|(1-2a)a(1-a)|\le1/(6\sqrt3)\lt1/10$ and $2a^2(1-a)\le8/27$. Consequently

```math
 n(\bar h-1/6)\ge
 -n\delta/9-\tfrac15 |1-r|-\tfrac{32}{27}\left(\tfrac34+\tfrac{2-3r}n\right)
 \tag{6}
```

by (1) and (3), taking the expectation of the linear term before estimating it.

If $r\ge8/5$, (4) implies $n\delta\le r$. Combining (2), (5) and (6) would give

```math
 0\ge r^2+(r-1)/4-r/4-(9/20)(r-1)-2 .
```

The right side is positive at $8/5$ and increasing thereafter. Hence $r\lt8/5$, and (4), (1) now give

```math
 b/24\le n\delta\lt 8/5-(6/5)h_0\le7/5+2\delta/15 .
```

For $n\ge34$ this forces $b\lt34$. For smaller orders simply use $b\le n$. This completes the finite bound.
