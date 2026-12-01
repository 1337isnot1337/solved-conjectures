# Iterations needed to cross an interval or reach a square

Partial results for the [Erdős–Graham coalescence problem](https://www.erdosproblems.com/414). Write $h(n)=n+\tau(n)$. Distances in this note are measured in actual iterations of $h$.

**Uniform passage bound.** Fix $0<\delta<1$. An orbit starting at $a$ takes at least $c_\delta H/(\log a)^B$ iterations to first reach or exceed $a+H$, whenever $a^\delta\le H\le a$ and $a$ is sufficiently large. One can take

```math
B=\min_{q>1}\frac{2^q-1}{q-1}=2.98820\ldots .
```

**Proof.** For fixed real $q>1$, Shiu's short-interval estimate for nonnegative multiplicative functions gives

```math
\sum_{a\le n\lt a+H}\tau(n)^q\ll_{q,\delta}H(\log a)^{2^q-1}.
```

Indeed, at a prime the multiplicative function has value $2^q$, and at a prime power of exponent $j$ its value $(j+1)^q$ is at most $2^{qj}$. It satisfies a subpower growth bound by the standard divisor bound. Apply Shiu with modulus one and a length exponent smaller than $\delta$, then use Mertens' estimate for the sum of reciprocal primes. Rounding interval endpoints does not affect the estimate. [Shiu, Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

If the first crossing occurs on step $L$, all $L$ starting points of these steps are distinct integers in the interval. Their increments sum to at least $H$. Hölder's inequality gives

```math
H^q\le L^{q-1}\sum_{a\le n\lt a+H}\tau(n)^q.
```

Rearranging gives the bound with exponent $(2^q-1)/(q-1)$. This tends to infinity at both ends of $1<q<\infty$. Its unique minimizer is the root of $(q-1)2^q\log2-2^q+1=0$, since the left side increases strictly on this range. The root is approximately 2.108046. Taking $q=2$ alone gives the simpler exponent 3.

**Adjacent starts.** Let $L(n)$ be the minimum of $\max(i,j)$ over all equalities $h^i(n)=h^j(n+1)$ with nonnegative $i,j$. Set $L(n)=\infty$ when there is no such equality. There is a uniform implied constant such that for large $X$ and $X^{-1/8}\le\eta\le1$, all but $O(\eta X+\sqrt X)$ integers $n$ in $[X,2X]$ satisfy

```math
L(n)\gg \frac{\eta\sqrt X}{(\log X)^B}.
```

Discard starts within $\lceil\eta\sqrt X\rceil+2$ below a square, including the square itself. There are $O(\sqrt X)$ relevant squares, giving the stated exceptional-set bound. For a remaining pair, the first $H=\lfloor\eta\sqrt X\rfloor$ integers from either start contain no square. Opposite parities cannot meet before some trajectory has visited a square and then used its outgoing edge. The uniform passage bound applies to that trajectory, for example with $\delta=1/3$ for all sufficiently large $X$. In particular one may take $\eta=1/\log\log X$ to obtain a density-one result. Earlier work identifies the parity obstruction and reports numerical step counts for adjacent pairs. [Szczupak, §3](https://doi.org/10.5281/zenodo.22757690)

**Consequence for a proposed separation by parity.** Suppose $C$ is an invariant binary coloring, with colors denoted by 0 and 1. Write $D_C(X)$ for the number of disagreements between $C(n)$ and $n\bmod2$ up to $X$. Let $A_C(K)$ count roots $K\le s<2K$ for which $C(s^2)=s\bmod2$. For large integers $K$,

```math
D_C(4K^2)\gg \frac{K}{(\log K)^B} A_C(K).
```

For each such root the outgoing square edge switches parity but preserves $C$. Starting at $a=h(s^2)$, the orbit keeps its new parity until the next square or beyond. For large $s$, the divisor bound gives $\tau(s^2)<s/2$, so the whole interval $[a,a+s)$ lies strictly inside the annulus between $s^2$ and $(s+1)^2$. Every start of a step used to cross this interval is a disagreement. The passage estimate gives $\gg s/(\log s)^B$ of them. Distinct roots have disjoint annuli, so the estimates add. For example, if $D_C(X)=o(X/(\log X)^B)$, then on a density-one set of square roots the color of the square must already agree with the parity *after* its outgoing edge.

The passage estimate constrains the speed and possible color of an orbit. It supplies no upper bound on its time to a merger.
