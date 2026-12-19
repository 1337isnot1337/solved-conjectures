# Consequences for arbitrary residue classes and Jacobsthal gaps

[Lower sieve](missing-primes.md) · [Audit](missing-primes-audit.md)

Keep the notation of the [theorem](missing-primes.md). The interval length is $N$, $L=\log N$, and $V$ and $M$ refer only to the selected and omitted primes up to $\sqrt N$, respectively. Constants below are absolute.

## Which large primes can finish a cover?

For selected primes $`\sqrt N\lt p\le N`$, define

```math
 W(p)=\min\left(\frac1V,\frac{L}{1+\log(N/p)}\right).
```

With one arbitrary class per selected prime, we have for $`\sqrt N\le z\le N`$

```math
 \frac{S(z)}{NV}\ge
 c\frac{M}{L}-\frac{C}{L}
 -C\sum_{\substack{\sqrt N\lt p\le z\\p\in\mathcal P}}\frac{W(p)}p.
 \tag{1}
```

Indeed the class for $p$ has at most $2N/p$ terms in the interval. Index them consecutively. For each earlier $`q\le\sqrt N`$ the forbidden class on these indices is again one residue modulo $q$, since $p$ is invertible modulo $q$. Write $J$ for the number of terms, which is comparable to $N/p$. If $J$ is large, apply the upper estimate at the cube root from [section 1](missing-primes.md#1-filling-the-omitted-primes) to the interval of indices, adding independent classes at every missing prime below $J^{1/3}$ and dividing out their product. This gives at most

```math
 \ll J\prod_{\substack{q\lt J^{1/3}\\q\in\mathcal P}}(1-1/q)
 \ll J V\frac{L}{1+\log J}
```

survivors of the smaller primes, by Mertens' theorem. The cutoff is below $\sqrt N$. The bound holds also for bounded $J$ since $`V\gg1/L`$. Take the better of the two bounds and subtract the resulting sum from the square-root estimate. This proves (1).

In particular, for $`\sqrt N\le z\le N^{3/5}`$, all $W(p)$ in (1) are bounded. Hence

```math
 S(z)\ge \frac{NV}{L}
 \left(c M-C\big(1+\log(z/\sqrt N)\big)\right)
 \tag{2}
```

by Mertens' prime reciprocal estimate. In every full cover in this range, the sum of $`(\log q)/q`$ over all omitted primes up to $\sqrt N$ must be $`O(1+\log(z/\sqrt N))`$.

## Exceeding the square root by a fixed power

Suppose that $`\sum_{p\in\mathcal P}1/p\le K`$. Then $`V\gg e^{-K}`$, by summing the quadratic errors in the logarithm, and

```math
 M\ge c L e^{-K}-C .
 \tag{3}
```

For (3), take $`u=\exp(a L e^{-K})`$ with a sufficiently small absolute $a>0$. If $u$ is larger than an absolute constant, the reciprocal sum of all primes in $`(u,\sqrt N]`$ is $`K+\log(1/(2a))+O(1/\log u)\ge K+1`$. Thus the omitted primes there contribute at least $\log u$ to $M$. If $u$ is bounded, enlarge $C$.

Consequently there are absolute $c_0,c_1,C_0>0$ such that whenever $`L e^{-K}\ge C_0`$,

```math
 S\left(N^{1/2+c_0 e^{-K}}\right)\ge c_1 N e^{-2K}.
 \tag{4}
```

Choose $`c_0\le1/10`$ small enough in (2) and absorb the constant by increasing $C_0$. More generally, every full cover whose primes are at most $`z\in[\sqrt N,N^{3/5}]`$ has cost at least

```math
 \log\log N-\log\big(1+\log(z/\sqrt N)\big)-O(1).
 \tag{5}
```

For instance, if $`z=\sqrt N(\log N)^A`$ with fixed $A>0$, this is $`\log\log N-\log\log\log N-O_A(1)`$. Formula (1) also allows primes all the way to $N$ if their weighted tail is sufficiently small. It does not rule out a tail of fixed positive cost.

## A bound depending on the support of a modulus

For a finite set $P$ of $r\ge2$ primes, let $j(P)$ be the least length such that every interval of that length contains an integer coprime to their product. Put

```math
 M_P(y)=\sum_{\substack{q\le y\\q\notin P}}\frac{\log q}q.
```

We have

```math
 j(P)\ll (r\log(2r))^2\exp\big(-c_2 M_P(r)\big)
 \tag{6}
```

for an absolute $c_2>0$. Thus whenever $`\sum_{p\in P}1/p\le K`$ we have, for a further absolute $c_3>0$,

```math
 j(P)\ll r^{2-c_3 e^{-K}}\log^2(2r).
 \tag{7}
```

In particular this is a power saving for every fixed budget. It applies even if the prime factors are individually unrestricted in size. The Chinese remainder theorem makes a covered interval with arbitrary classes equivalent to a translated interval covered by the zero classes.

To see (6), take a longest covered interval of length $N=j(P)-1$. Bounded lengths can be absorbed into the implied constant on choosing $c_2$ small, since $`M_P(r)\le\log r+O(1)`$. By [Iwaniec's Theorem 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa19/aa1911.pdf#page=2) we have $`N\ll (r\log(2r))^2`$. In particular $`L\ll\log(2r)`$.

Write $M=M_P(\sqrt N)$. If $M$ exceeds a sufficiently large absolute constant, choose $`Z=\sqrt N\exp(bM)`$ with small absolute $b>0$. Since $`M\le L/2+O(1)`$, we can take $`Z\le N^{11/20}`$. Estimate (2) leaves at least $`c NVM/L`$ positions after the primes through $Z$. Each remaining prime covers at most $`O(NV/Z)`$ of these positions. For $`p\le N^{3/5}`$ this follows from the progression estimate proving (1), and for larger $p$ use $`1+N/p\le1+N^{2/5}\ll NV/Z`$. Hence

```math
 r\gg \frac{M Z}{L},
 \qquad
 N\ll (r\log(2r))^2\exp(-2bM).
```

The last bound holds also for bounded $M$ by the quoted theorem. If $`M\ge M_P(r)/2`$ it proves (6). Otherwise $`\sqrt N\lt r`$ and Mertens' estimate gives

```math
 M_P(r)/2\le M_P(r)-M
 \le \log(r/\sqrt N)+O(1),
```

which is even stronger. This proves (6). Applying the argument of (3) with $\sqrt N$ replaced by $r$ yields (7).

In particular, along any sequence attaining $`j(P)\ge r^{2-o(1)}`$ as $r\to\infty$, the omitted reciprocal mass between $r^\delta$ and $r$ tends to zero for every fixed $`0\lt\delta\lt1`$. Indeed (6) forces $`M_P(r)=o(\log r)`$, and each omitted prime in this interval has logarithm at least $\delta\log r$.
