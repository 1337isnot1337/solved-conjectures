# A positive proportion of starts exclude every powerful number

**Theorem.** There is a constant $\delta>0$ such that for every sufficiently large $X$, at least $\delta X$ integers $m\in[X,2X]$ admit a prime $p=p(m)$ with $v_p(S)=1$ for every factorial sum $S$ whose least index is $m$. In particular the least indices admitting a powerful sum have upper natural density strictly less than one.

There are also long consecutive runs of excluded starts. For each fixed $0<c<1/\log 2$, for all but $o(X/\log X)$ primes $p\in[3X/5,4X/5]$, the **same** prime works at every $m=2p-t$ with $3\le t\le c\log X$.

## Most primes work for a whole run

Put $H=\lfloor c\log X\rfloor$. For each offset $t$ and prefix $J$ use the nonzero integer $B_{t,J}$ of the [local calculation](least-index.md). The logarithm of the product of their absolute values for $3\le t\le H$ is at most

```math
\sum_{t=3}^H 2^{t-1}\log(3(t-1)!)\ll 2^H H\log H.
```

A prime $p\ge 3X/5$ dividing this product costs at least $\log(3X/5)$ in that budget. The number of such primes is $o(X/\log X)$ since $c\log 2<1$. This counts the union over every subset of offsets, regardless of which later factorials might be chosen.

For each remaining prime and each $3\le t\le H$, put $m=2p-t$. For large $X$ we have $p\le m<2p$, so $v_p(m!)=1$. The identity $S/m!\equiv B_{t,J}\pmod p$ shows that the valuation stays one for every $S\in A_m$. This proves the assertion about runs.

## Removing multiplicities

Let $I(m)$ count the remaining primes producing the start $m$. All these starts lie in $[X,2X]$. By the prime number theorem and the size of the discarded set,

```math
\sum_m I(m)=(H-2)\big((1/5+o(1))X/\log X\big)\asymp_c X .
```

If two distinct primes $p,p+d$ contribute to the same $m$, then $1\le d\le H/2$, and a given pair supplies at most $H$ starts. For large $X$ both primes are odd, so only even $d$ occur. The uniform prime-pair upper-bound sieve gives

```math
\#\{p\le X:p,\ p+d\text{ prime}\}
\ll \frac{X}{(\log X)^2}\frac{d}{\varphi(d)}.
```

This is Ford's Corollary 2.6 with $2m$ there equal to the even gap $d$. The estimate $\sum_{d\le H}d/\varphi(d)\ll H$ follows by expanding $d/\varphi(d)=\sum_{e\mid d}\mu^2(e)/\varphi(e)$ and using the convergence of $\prod_p(1+1/(p(p-1)))$. Therefore $\sum_m I(m)^2\ll_c X+XH^2/(\log X)^2\ll_c X$. Cauchy–Schwarz gives $`\#\{m:I(m)>0\}\gg_c X`$. Fix any one admissible $c$ to obtain an absolute $\delta$. Applying the dyadic bound at $X=Y/2$ also gives the claimed upper natural density for eligible starts up to $Y$. [Ford, Sieve Methods, Corollary 2.6](https://ford126.web.illinois.edu/sieve2023.pdf)

The argument needs a valuation of exactly one. The all-exponents proof can use coprime valuations larger than one and so has a different exceptional set. Neither result controls the total number of sums arising from a fixed exceptional start.
