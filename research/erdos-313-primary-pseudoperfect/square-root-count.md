# A square-root upper bound for all primary pseudoperfect numbers

Let $A(X)$ count the integers $1<n\le X$ satisfying $1/n+\sum_{p\mid n}1/p=1$. Then, with an absolute implicit constant,

```math
 A(X)\ll \sqrt X .
```

The count includes all prime supports. The argument uses the square-modulus spacing from Yu's short-interval paper. Its additional ingredient is to bound divisor gaps by the largest number of prime factors in any single dyadic interval and count that statistic on the complementary divisors separately. [Yu, Theorem 1 and divisor spacing](https://doi.org/10.5281/zenodo.24720979) · [Previous factor-count cutoff](full-support-count.md)

## Reciprocal tails control divisor gaps

An exact solution is squarefree, as is seen by multiplying the defining equation by $n$ and reducing at each prime factor. For squarefree $n$ define

```math
 M(n)=\max_{j\ge1}\#\{p\mid n:2^j\le p<2^{j+1}\}.
```

Fix an ordered prime prefix of product $b$, possibly the empty prefix $b=1$, and let $p$ be its next prime. The positive remaining deficit $1-\sum_{r\mid b,\ r\ {\rm prime}}1/r$ is at least $1/b$. If $2^j\le p<2^{j+1}$, it is at most

```math
 \frac1n+M(n)\sum_{i\ge j}2^{-i}
 \le \frac{1+4M(n)}{p}.
```

Thus $p\le Kb$ for $K=1+4M(n)$. The divisors of $n$ have successive ratios at most $K$. Indeed the intervals $[d/K,d]$ over divisors of the current prefix cover $[1/K,b]$ by induction. Adjoining $p$ adds their $p$-multiples, starting at $p/K\le b$, so the cover extends to $bp$.

For $X\le n\le2X$ choose a divisor in $[\sqrt n,K\sqrt n]$. Both it and its complementary divisor belong to $[\sqrt X/K,K\sqrt{2X}]$. At least one of them contains $t=\lceil M(n)/2\rceil$ distinct primes from the bin realizing $M(n)$, since $n$ is squarefree.

## Counting prime clusters on one divisor

For $t\ge2$ and $Y\ge2$ the number of integers $d\le Y$ divisible by at least $t$ distinct primes from some one dyadic bin is at most

```math
 \frac{Y}{t!}\sum_{j\ge1}
   \left(\sum_{2^j\le p<2^{j+1}}\frac1p\right)^t
 \le 2Y\frac{C^t}{t!}
```

for an absolute $C$. To prove the first bound count multiples of each product of $t$ distinct primes. For the second, Chebyshev's bound $\pi(u)\ll u/\log u$ makes the inner sum at most $C/j$ and $\sum_{j\ge1}j^{-t}\le2$. For $t=1$ use the trivial bound $Y$.

Every squarefree divisor $d$ specifies a unique class modulo $d^2$ for solutions that it divides. For each $p\mid d$ multiply the unit-fraction identity by $n$ and reduce modulo $p$ to obtain $(d/p)(n/d)\equiv-1\pmod p$. The resulting classes for $n/d$ combine modulo $d$. Therefore each eligible $d\ge\sqrt X/K$ accounts for at most $1+K^2$ solutions in $[X,2X]$.

Partition by the exact value $m=M(n)$. With $K=1+4m$ and $t=\lceil m/2\rceil$, the number in this class, for $t\ge2$, is bounded by

```math
 2\sqrt{2X}\, K(1+K^2)\frac{C^t}{t!}.
```

The classes $m=1,2$ each contribute $O(\sqrt X)$ by the same divisor spacing. The displayed bound is summable in $m$ and gives $O(\sqrt X)$ on the dyadic segment. A geometric sum gives the stated global result. The proof also shows that for some absolute $c>0$ the number with $M(n)\ge T$ is $O(\sqrt X\exp[-cT\log T])$ for $T\ge2$.

## Three comparable large primes are exceptional at this scale

Fix a real factor $B\ge1$. Among solutions up to $X$, those having three distinct primes in $[y,By]$ for some $y\ge Z$ number $o(\sqrt X)$ as $Z\to\infty$, uniformly in $X\ge2$. To see this, first discard $M(n)>T$ by the factorial tail. On the remaining solutions the complementary divisors are balanced with a constant depending only on $T$. One half contains two of the three primes. If $2^j\le y<2^{j+1}$ they lie between $2^j$ and $B2^{j+1}$. The reciprocal prime mass in this enlarged interval is $O_B(1/j)$ by Chebyshev's bound. Counting pairs as above but summing only $j\ge\lfloor\log_2 Z\rfloor$ gives $O_{B,T}(\sqrt X/\log Z)$ after divisor spacing and dyadic summation. Let $Z$ and then $T$ tend to infinity.

These are upper bounds. They supply neither infinitely many solutions nor an absolute upper bound on their sizes. [Original infinitude question](https://www.erdosproblems.com/313)
