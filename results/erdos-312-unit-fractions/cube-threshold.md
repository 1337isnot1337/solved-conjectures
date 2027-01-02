# A cube-root threshold for the exponential gap in Erdős 312

**Partial theorem, 12 December 2026.** For a finite multiset $A$ of positive integers put

```math
 M(A)=\sum_{n\in A}\frac1n,\qquad
 \Delta(A)=1-\max_{S\subseteq A,\ M(S)\le 1} M(S).
```

All submultisets respect multiplicities. Write $P_A(L)$ for the number of **distinct** primes below $e^L$ dividing at least one member of $A$.

**Theorem.** If $\Delta(A)>0$, put $x=\max(x_0,\log(1/\Delta(A)))$ for a sufficiently large absolute constant $x_0$. Then

```math
 M(A)\le P_A\big(x^{1/3}(\log x)^8\big)+C x \tag{1}
```

with an absolute $C$. In particular, for large $K$, the hypotheses

```math
 M(A)>K,\qquad P_A\big(K^{1/3}(\log K)^8\big)\le K/2
```

give $\Delta(A)\lt e^{-cK}$ with an absolute $c>0$. Indeed when $x\le K$, monotonicity in (1) gives $x>K/(2C)$, and we may decrease $c$. No restriction on multiplicities or on composite denominators is imposed.

This lowers the cutoff in the [previous large-prime theorem](heavy-primes.md) from $\sqrt K$ to $K^{1/3}(\log K)^8$. The unrestricted [Erdős–Graham question](https://www.erdosproblems.com/312) remains open here. A sequence with $K\to\infty$, $M(A)>K$ and $x=o(K)$ would require at least $(1-o(1))K$ distinct prime divisors below this smaller cutoff in logarithmic size.

## 1. A subsum on large primes

Take $x$ sufficiently large and write

```math
 N=e^x,\quad u=\log x,\quad L=x^{1/3}u^8,\quad
 D=x/L,\quad k=\lceil\sqrt D\rceil .
```

We claim that for $T=\lceil C_0 x\rceil$ distinct primes $p\ge e^L$, each available at least $p/L$ times, some reciprocal subsum lies strictly between $1-N^{-1}$ and 1. Choose a large absolute $B$ first, then an absolute $C_0$ sufficiently large in terms of $B$. All asymptotics take these constants fixed.

**Two scales.** Use the [mixture argument](prime-spectrum.md#2-a-subsum-using-several-scales) at scales $s=L$ and $s=Bx$. Put

```math
 a_{p,s}=\lfloor p/s\rfloor,\qquad
 G_s=\sum_p a_{p,s}/p,\qquad \theta_s=1/G_s .
```

Independently for each prime, choose scale $s$ with probability $\theta_s$ and then take a uniform number of copies in $`\{0,\ldots,a_{p,s}\}`$. Choose no copies with the remaining probability. The alternatives are disjoint. For large $x$ we have $s/T\le\theta_s\le 2s/T$, so $\sum_s\theta_s\le1/2$. The sum $Y$ has mean 1, with each scale contributing half. Its variance satisfies $\sigma^2\asymp1/L$: each summand is in $[0,1/L]$ and the conditional variances at scale $L$ contribute $`\gg T\theta_L/L^2`$.

Write $`\psi(t)=\mathbb E e^{it(Y-1)}`$ and $z=|t|/(2\pi)$. Use the same centered residues $`r_p(z)=z-p\lfloor z/p+1/2\rfloor`$ for real arguments. The small-frequency comparison and the mixture estimate [(4) and (5)](prime-spectrum.md#2-a-subsum-using-several-scales) give, with absolute constants,

```math
 \left|\psi(t)-e^{-\sigma^2 t^2/2}\right|
 \ll |t|^3 L^{-2} e^{-c_1t^2/L}\qquad (|t|\le\eta L)
```

and, at all frequencies,

```math
 |\psi(t)|\le\exp\left(-c_2\sum_s\frac{s}{T}
     \sum_p\min(1,|r_p(z)|^2/s^2)\right). \tag{2}
```

The first estimate only requires the summand and variance bounds just proved. The second uses the unused probability of at least $1/2$ and the uniform geometric sum at each active scale.

**A coarse count.** The number of integers $0\le n\le N^3$ with at least half the primes satisfying $|r_p(n)|\le x^2$ is at most $\exp(O(Du))$. We recall the argument to specify the applicable range. Given $m$ such integers, sample $`h=\lceil(\log_2 m)/3\rceil`$ primes uniformly with replacement. Keep integers passing every sampled test. Their expected number is at least $m2^{-h}$. Two different integers agree in residue on at most $3D$ primes by taking their product. Hence the expected number of pairs agreeing on the whole sample is at most $`m^2(3D/T)^h\le m^{-2}`$ for large $x$. Delete one integer per collision. For sufficiently large $m$, some sample retains at least $\sqrt m$ distinct columns of residues.

The matrix of those columns has rank $O(D)$. Indeed, in each minor of order $`b=\lceil10D\rceil`$ of the integer matrix $`((n-r_p(n))/p)`$, multiplication of each row by its prime gives a common row minus a small row. As in [the packing proof](prime-spectrum.md#1-packing-almost-simultaneous-residues), the absolute determinant before scaling is at most

```math
 (1+b e^{3x})(\sqrt b\, x^2 e^{-L})^b\lt1 .
```

Recovering the residues costs at most one in rank. Restrict to independent rows. Each has at most $2x^2+1$ values and they distinguish the columns, giving the asserted bound.

**Integration.** Consider $\eta L\le |t|\le N^3$ and round $z$ to a nearest integer $n$. Whenever $|r_p(z)|\lt Bx$ we have $|r_p(n)|\le x^2$ for large $x$. Call such primes with $|r_p(z)|\lt Bx$ good. Each possible $n$ costs at most $4\pi$ in measure on the $t$ axis.

1. If fewer than half the primes are good, (2) at scale $Bx$ gives $|\psi(t)|\le e^{-c_2Bx/2}$. Take $B$ large enough for the integral to be $o(1)$.
2. If at least half are good but at least $T/(4k)$ are bad, use the coarse count and scale $Bx$ to bound the integral by $`\exp(O(Du)-c_2 Bx/(4k))=o(1)`$, since $L/(ku)$ tends to infinity.
3. Otherwise the [simultaneous residue estimate (1)](curve-sieve.md#statement) leaves at most $\exp(O(ku))$ integers. Fix $0\lt\kappa\lt\min(1,\eta/(4\pi))$. At most $`(2\kappa L+1)4D\le T/2`$ primes have $|r_p(z)|\lt\kappa L$. They divide one of the positive integers in that window about $z$, each at most $2N^3$, and we chose $C_0$ large. The scale $L$ gives an integral at most $`\exp(O(ku)-c_2\kappa^2 L/2)=o(1)`$.

As in the [weighted frequency test](frequency-count.md#a-weighted-frequency-test), use the tent $g(y)=\max(0,1-2|y+1/2|)$ and a Gaussian $Z$ of mean 1 and variance $\sigma^2$. The small-frequency error has integral $O(1)$, the Gaussian beyond $\eta L$ has negligible integral and the tent transform is $O((1+|t|)^{-2})$. Hence Fourier inversion yields

```math
 \mathbb E g(N(Y-1))=\mathbb E g(N(Z-1))+O(1/N).
```

Indeed frequencies beyond $N^3$ cost $O(N^{-2})$ after rescaling the tent. The Gaussian main term is $\asymp\sqrt L/N$, so the expectation is positive. This proves the subsum claim.

## 2. Mass after compression

Apply the [compression and composite bound](frequency-count.md#consequences-for-the-question) after removing an optimal submultiset. All new subsums lift to the original multiset. The remaining mass outside $O(x)$ comes from primes with compressed multiplicities $m_p$ satisfying

```math
 (\log p)/x\lt m_p/p\lt1 .
```

Those below $e^L$ cost at most $P_A(L)$, since compression only takes divisors. By [the earlier heavy-prime estimate (2)](heavy-primes.md#a-uniform-estimate-for-the-heavy-primes), only $O(D^2)$ of these primes lie above or at $e^L$. Its range $16\log x\le L\le x$ holds here. Those among them with $m_p/p\lt1/L$ therefore cost

```math
 O(D^2/L)=O(x^2/L^3)=O(x/u^{24}).
```

The others have fewer than $T$ distinct primes by Section 1, since a gap of at least $1/N$ excludes the strict subsum there. Their combined mass is $O(x)$ as well. Restoring at most one for the optimal subsum proves (1).

## 3. Sources and checks

The source is [Erdős and Graham, 1980, printed p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=36). The method builds on the compression and Fourier comparison of [Samuel Korsky, v2](https://arxiv.org/abs/2607.04157v2), the repository's [composite estimate](frequency-count.md), [prime packing](prime-spectrum.md) and [heavy-prime bound](heavy-primes.md). The change is the estimate on the third range and the choice of two scales. It uses the new [curve argument](curve-sieve.md) in place of a linear rank bound there.

The [prior screen](prior-art.md) and [12 December claim](https://github.com/1337isnot1337/solved-conjectures/issues/1343#issuecomment-7651717961) describe the bounded literature and duplication checks. I also checked the short-interval inverse-sieve comparison in [Croot, Mao and Yip, Theorem 1.3](https://arxiv.org/pdf/2510.08862v2#page=3). That theorem imposes every constraint, and for interval length of order $x$ its displayed prime-count hypothesis in a dyadic range of size $y$ at upper search limit $e^{3x}$ is of order at least $x^2/\log y$. Here the prime family can be arbitrary above $e^L$, with only a constant multiple of $x$ primes and some constraints missing for each integer. Searches on the inverse sieve, simultaneous small residues and the unit-fraction question turned up no matching result. This does not certify priority.

The [finite check](check_curve_sieve.py) exercises the determinant and interpolation steps and the probability laws. It is a cross-check of examples. The proof is written, with author checks only. A [partial Lean formalization](FORMALIZATION.md) derives the theorem from the analytic estimates, which it assumes.

[Counting lemma](curve-sieve.md) · [Result and scope](README.md) · [Issue 1343](https://github.com/1337isnot1337/solved-conjectures/issues/1343)
