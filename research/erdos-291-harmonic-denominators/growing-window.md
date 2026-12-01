# Avoiding a growing set of small primes together with the large primes

Write $q_n=L_n/d_n$ as on the [landing page](README.md). For fixed $0<a<b<1$ put, for sufficiently large $n$,
```math
y_a(n)=a\,\frac{(\log\log n)(\log\log\log n)}{\log\log\log\log n}.
```

**Theorem.** There is a set $A$ of integers with divergent reciprocal sum such that, for every sufficiently large $n\in A$, every prime divisor of $q_n$ belongs to the single interval
```math
y_a(n)\lt p\le n/(\log n)^{2-b}.
```
More precisely, for every $\delta>0$ and all sufficiently large $X$,
```math
\sum_{\substack{n\in A\\n\le X}}\frac1n\ge (\log X)^{1-a-\delta}.
```
The interval still allows prime divisors. The lower bound measures indices surviving both exclusions and does not count known full denominators.

## A uniform lower bound for simultaneous small-prime avoidance

Let $T$ be large, and take all primes up to
```math
y=a\frac{(\log T)(\log\log T)}{\log\log\log T}.
```
Partition each phase circle for $1/\log p$ into $J=\lceil100\log y\rceil$ equal arcs. There are $H=J^{\pi(y)}$ boxes. The prime number theorem gives $\log H=(a+o(1))\log T$: indeed $\log y\sim\log\log T$ and $\log J\sim\log\log\log T$.

Assign the integers from zero through $N=\lfloor T/2\rfloor$ to their boxes according to their simultaneous phases. Cauchy–Schwarz gives at least $((N+1)^2/H-(N+1))/2$ unordered pairs in the same box. Since $H=T^{a+o(1)}=o(N)$ and each positive difference occurs in at most $N+1$ pairs, there are $\gg T/H$ distinct positive integer differences $s$ for which, for every $p\le y$, there is an integer $m_p$ with
```math
|s-m_p\log p|\le(\log p)/J\le1/100.
```
For every $t\in[s+1/8,s+1/4]$ one then has $0<t-m_p\log p<\log 2$. Thus $e^t$ lies in $[p^{m_p},2p^{m_p})$ for all $p\le y$. The exponents are nonnegative, the endpoints are integers, and $\lfloor e^t\rfloor$ has leading digit one in every one of these bases. Shiu's criterion clears them all. The intervals of length $1/8$ are disjoint and contained in $[0,T]$, so their total length is $T^{1-a+o(1)}$ or greater.

## Removing the large primes on the same indices

By the [large-prime block estimate](large-primes.md), the time in $[U,2U]$ on which $n=\lfloor e^t\rfloor$ has a cancellation prime greater than $n/(\log n)^{2-b}$ is $O_b(U^{1-b})$. Indeed $n/p\le(2U)^{2-b}$, which is at most $U^2$ for large $U$. Dyadic summation gives a total exceptional time $O_b(T^{1-b})$ up to $T$. Since $b>a$, subtracting it from the simultaneous small-prime windows preserves the lower bound $T^{1-a-o(1)}$ for surviving time.

For large $n\le e^T$, eventual monotonicity gives $y_a(n)\le y$. Take $A$ to be the indices meeting the two stated prime exclusions and use the integer-weight comparison from the [logarithmic-density proof](log-density.md). This gives the displayed harmonic-mass estimate after decreasing the exponent by any fixed $\delta>0$.
