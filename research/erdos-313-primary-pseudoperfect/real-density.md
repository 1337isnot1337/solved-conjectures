# Where the real density of a terminal split comes from

For a terminal prime $p>3$ let $R>1$ and $c$ be positive integers with $cp=R+1$. Fix a width $k\ge3$. In the region where every coordinate lies between $p$ and $T$, the prime-weighted real singular integral for Wang's replacement equation has an explicit leading term of order $(\log\log T)^{k-2}$. Its entire leading coefficient comes from having exactly two bounded coordinates. For the ambient prefix 42 this integral and the [arithmetic local factors](singular-series.md) are both positive, although no exact five-prime replacement exists.

## The integral

Write $s=c/R$ and $b=1/p$. The terminal relation gives $b<s<2b$. Define the polynomial and the real integral on its zero hypersurface by

```math
H(x)=c\prod_i x_i-R\sum_i\prod_{j\ne i}x_j-1,
\qquad
J(T)=\int_{H(x)=0,\,p\lt x_i\lt T}
\frac{dS(x)}{\lVert\nabla H(x)\rVert\prod_i\log x_i}.
```

Here $dS$ denotes Euclidean surface measure. Put $w(v)=1/(v\log(1/v))$. For ordered tuples with labeled coordinates, the asymptotic is

```math
J(T)\sim
\binom{k}{2}\frac{(\log\log T)^{k-2}}{R}
\int_{s-b}^{b} w(v)w(s-v)\,dv .
```

The coefficient is positive and finite because $0<s-b<b<1$. Requiring strictly increasing coordinates divides the coefficient by $k!$, by symmetry. The equality sets have surface measure zero, since fixing a pair of coordinates equal gives a lower-dimensional subset.

**Proof.** Put $y_i=1/x_i$. In the coarea integral the product Jacobian and the factor $\prod x_i$ in $H$ leave precisely the weights $`w(y_i)\,dy_i`$ against the level equation

```math
R\sum_i y_i+\prod_i y_i=c,
\qquad 1/T\lt y_i\lt b.
```

Explicitly, integrating out $y_1$ substitutes

```math
y_1=\frac{c-R\sum_{i=2}^k y_i}{R+\prod_{i=2}^k y_i}
```

and divides the integrand by $R+\prod_{i=2}^k y_i$. This derivative is at least $R$, so there is no singularity in the positive level surface.

Choose $0<\delta<s-b$ sufficiently small that $R(b+(k-1)\delta)+b\delta^{k-1}<c$. At least two coordinates exceed $\delta$, since otherwise even the displayed left side of the level equation is too small. On the part with at least three coordinates exceeding $\delta$, eliminate one of these coordinates. All weights with argument in $[\delta,b]$ are bounded, and each small free coordinate integrates to

```math
L_T=\int_{1/T}^{\delta}w(t)\,dt=\log\log T-\log\log(1/\delta).
```

Summing over the finitely many choices of large coordinates bounds this part by $O(1+L_T^{k-3})$.

On the part where exactly $y_1,y_2$ exceed $\delta$, give each of the other coordinates the probability measure $`w(t)\,dt/L_T`$ on $(1/T,\delta)$. These measures concentrate at zero: every fixed interval bounded away from zero has mass tending to zero. After eliminating $y_1$, the remaining integral over $y_2$ is uniformly bounded. As the small coordinates tend to zero this integral tends to

```math
\frac1R\int_{s-b}^{b} w(v)w(s-v)\,dv.
```

Indeed $y_1$ tends to $s-y_2$, and the restrictions $\delta<y_1,y_2<b$ select precisely $s-b<y_2<b$ in the limit, up to endpoints. Bounded convergence applies on the compact interval $[\delta,b]$. Integrating the resulting bounded function against the concentrating measures and restoring $L_T^{k-2}$ gives the formula. The choice of the two coordinates contributes the binomial factor.

## Consequence for prime searches

If the two bounded coordinates are instead restricted to primes coprime to $R$, the whole leading contribution disappears. Indeed they lie in the finite interval $(p,1/\delta]$. If the other $k-2$ coordinates can all tend to infinity along a sequence of exact real solutions with this restriction, pass to a subsequence with these two primes fixed at $a,b'$. The limiting equation requires $1/a+1/b'=c/R$. Its left denominator in lowest terms is coprime to $R$, whereas the right denominator is $R>1$ because $cp-R=1$. This is impossible. Further, coprimality with $R$ is automatic for each prime in any exact integral replacement, by reducing $H(x)=0$ modulo each prime divisor of $R$.

Thus even a divergent weighted real integral and an absolutely convergent positive singular series can coexist with failure at a genuine terminal port. The continuous main term depends on small coordinates over which averaging by a continuous prime weight loses essential arithmetic information. This analysis gives no lower bound for the number of genuine descendants as the terminal prefix itself varies.
