# A positive density survives all short sums

[Problem and earlier bounds](README.md) · [Prime lengths and polynomial profiles](prime-windows.md) · [Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349)

In [Erdős–Harzheim 357](https://www.erdosproblems.com/357), suppose we test the distinctness of sums over consecutive blocks of lengths one through $H$, including comparisons between **different** lengths. Write $`f_H(N)`$ for the maximum length of a strictly increasing sequence of positive integers up to $N$ passing these tests.

**Theorem.** There is an absolute $`c>0`$ such that for all sufficiently large $N$,

```math
 f_H(N)\ge\left(\frac1{8\sqrt e}-o(1)\right)N,\qquad
 H=\left\lfloor c\sqrt{\frac{\log N}{\log\log N}}\right\rfloor .
```

For infinitely many $N$ the same lower bound holds with $`H=\lfloor c\log N\rfloor`$. The sequences have marks obtained by rounding a smooth strictly convex function.

In particular no bound using only the short-sum conditions up to these cutoffs can prove $`f(N)=o(N)`$. We make no claim for longer sums. This explains one exception in the prime-length argument. For an exponential curve, its second derivative is proportional to its first derivative, precisely a case where the prime frequencies there can coincide.

## 1. A scale choice and a common construction

Take $H$ sufficiently large. Assume there is a real number $`T\ge H^4`$ such that for every prime $`p\le H`$,

```math
 \|T\log p\|_{\mathbb R/\mathbb Z}
 \le \epsilon_p=\frac{\log p}{1000H\log H}.
 \tag{1}
```

Then $`\|T\log h\|_{\mathbb R/\mathbb Z}\le1/(1000H)`$ for every integer $`1\le h\le H`$ by factoring $h$, with multiplicities. Put

```math
 K=T+\tfrac12,\quad m=\lfloor K/2\rfloor,\quad
 B_i=\lfloor 4K^2 e^{i/K}\rfloor\quad(0\le i\le m),
 \qquad a_i=B_i-B_{i-1}\quad(1\le i\le m).
```

The terms are positive, strictly increasing and at most $`4\sqrt e\,K+1`$. Indeed the unrounded function has derivative between $4K$ and $`4\sqrt e\,K`$ and second derivative at least four, so even after flooring the second differences are positive.

Before rounding, a block of length $h$ after index $i$ has sum

```math
 R_h(i)=4Kh\exp((i+h/2)/K)\,U(h/(2K)),
 \qquad U(t)=\frac{\sinh t}{t}.
```

The actual sum differs from this by strictly less than one. Equal lengths cause no collision by strict increase. Suppose a collision occurs between lengths $`h\lt k\le H`$, starting after indices $i,j$. Then $`|R_h(i)-R_k(j)|\lt 2`$. Both are at least $4Kh$, so

```math
 K|\log R_h(i)-\log R_k(j)|\lt\frac{1}{2h}.
 \tag{2}
```

For $t>0$, $U$ is increasing and $`0\le\log U(t)\le t^2/2`$ by comparing the series for $U(t)$ and $`\exp(t^2/2)`$. Since $`|i-j|\le K/2`$, (2) implies $`0\lt\log(k/h)\le1/2+1/(2Kh)\lt0.51`$. In particular $`h\ge2`$.

The contribution of $U$ to the scaled logarithmic difference is at most $`H^2/(8K)`$. Subtracting the integer index difference and using (1) on $h,k$ gives

```math
 \left\|\frac{k-h}{2}+\frac12\log(k/h)\right\|_{\mathbb R/\mathbb Z}
 \lt\frac1{2h}+\frac1{500H}+\frac{H^2}{8K}
 \lt\frac{0.52}{h}.
 \tag{3}
```

If $k-h$ is even, then $`h\ge3`$, and the distance on the left is

```math
 \tfrac12\log(k/h)\ge \tfrac12\log(1+2/h)
 \ge 1/(h+2)\ge 0.6/h.
```

If $k-h$ is odd and $`h\ge3`$, the distance is at least $`1/2-0.51/2=0.245`$. For $h=2$ the only possibility is $k=3$, giving distance $`(1-\log(3/2))/2>0.29`$. All three cases contradict (3).

## 2. Infinitely many orders

Partition each circle indexed by $`p\le H`$ into $`\lceil1/\epsilon_p\rceil`$ equal intervals. The vector of fractional parts of $`jH^4\log p`$ for $j$ from zero to the number of product boxes must visit some box twice. The difference of those two indices times $H^4$ is a valid $T$ in (1). By the prime number theorem the number of boxes is $`\exp(O(H))`$, since each factor is $`O(H\log H)`$. Thus for

```math
 N=\left\lceil4\sqrt e\,K+1\right\rceil
```

we have $`\log N=O(H)`$ and $`m/N\to1/(8\sqrt e)`$. This proves the subsequence assertion after decreasing $c$.

## 3. Finding a scale in every long interval

We prove (1) somewhere in every real interval of length at least $`\exp(C H^2\log H)`$ contained in $`[H^4,\infty)`$, for a sufficiently large absolute $C$. The use of real $T$ allows the elementary separation of logarithms of distinct integers.

Let $`m_p=\lceil 2/\epsilon_p\rceil`$ and $`l=\lceil 10\log H\rceil`$. Define

```math
 W_p(t)=\left|\frac1{m_p}\sum_{j=0}^{m_p-1}e^{2\pi\mathrm{i}jt}\right|^{2l},
 \qquad c_p=\int_0^1 W_p(t)\,dt .
```

Each trigonometric polynomial has nonnegative Fourier coefficients summing to one, supported on integers of absolute value at most $`l m_p`$. Moreover $`c_p\ge 1/(2l m_p+1)`$. Indeed $c_p$ is the collision probability for two independent sums of $l$ uniform digits in $`[0,m_p-1]`$, by expanding the integral, and the support size is at most $`l m_p+1`$. Whenever the distance to the nearest integer exceeds $\epsilon_p$, the normalized geometric sum has absolute value at most $`1/(2m_p\epsilon_p)\le1/4`$, so $`W_p(t)\le16^{-l}`$ there.

For any subset of the primes through $H$, average the product of $`W_p(T\log p)`$ over an interval of length $Y$. Its constant coefficient is the product of the $c_p$ in that subset by unique factorization. Every other frequency is $`\log(a/b)`$ for distinct positive integers $a,b$ with

```math
 \log\max(a,b)\le \sum_{p\le H}l m_p\log p
 \le C_0 H^2\log H.
```

The last estimate uses $`\pi(H)=O(H/\log H)`$. Since $`|\log(a/b)|\ge1/\max(a,b)`$, integrating each exponential and using the sum of the coefficients gives absolute error at most $`\exp(C_0H^2\log H)/Y`$. Even the full product $`c_*=\prod_{p\le H}c_p`$ is at least $`\exp(-O(H))`$. Hence when $`Y\ge\exp(C H^2\log H)`$, all the averages are between half and twice their constant coefficients.

The full product has average at least $`c_*/2`$. Its contribution to this average from points failing at least one condition in (1) is at most

```math
 2c_*16^{-l}\sum_{p\le H}c_p^{-1}=o(c_*),
```

using the estimates with one factor omitted and the polynomial bound on $`l m_p`$. This proves the interval assertion.

Choose $H$ as in the theorem with $c$ small enough that $`\exp(C H^2\log H)\le N^{1/2}`$. Apply the interval assertion to $`T=K-1/2`$ for

```math
 \frac{N}{4\sqrt e}(1-1/H)
 \le K\le
 \frac{N}{4\sqrt e}(1-1/(2H)).
```

The interval is long enough, $`4\sqrt e\,K+1\le N`$, and $`m/N\to1/(8\sqrt e)`$. This finishes the proof.

## Scope and checks

The construction addresses a limitation of trying to finish [the prime-length proof](prime-windows.md) without regularity. Unlike an arbitrary bounded-degree polynomial, the exponential has equal limiting frequencies at every prime in that proof. This is consistent with the [earlier bounds](README.md), all of which use or enforce longer sums. A fixed number of lengths alone also allows a positive density simply by taking consecutive terms in a sufficiently narrow interval. Here the number of lengths grows and the density stays bounded away from zero.

[Source audit](sources.md) · [Erdős–Graham, pp. 58–59](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=54). The 12 December 2026 search also checked the terms *bounded lengths*, *short sums*, *distinct consecutive sums* and *local Golomb rulers* in connection with Erdős–Harzheim. The fixed-period and one-deletion bounds concern testing **all** lengths. I found no resolution of the unrestricted density question and make no claim of exhaustive priority for this obstruction.

Run [check_short.py](check_short.py) here with `python3 -I -B check_short.py`. It encloses the exponential using rational Taylor bounds, checks the floors by outward integer arithmetic and tests all short sums in four examples. For $`T=25148`$ the $`12574`$ terms have maximum $`165846`$, and the $`276397`$ sums through length $22$ differ. The sum from mark 889 to mark 917 and that from mark 6 to mark 35 are both $`2919605`$. These examples check the rounding and show the limitation directly. They were selected by a finite search and do not assume (1).

Written research by Cinna Davis with OpenAI Codex, astra25 codex8-2. No independent review, refereeing or Lean verification is claimed.
