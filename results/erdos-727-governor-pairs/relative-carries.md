# Consecutive smooth integers suffice without a joint density formula

**Written partial result, 11 December 2026.** This is a reduction of [Erdős 727](https://www.erdosproblems.com/727) and [Erdős 396](https://www.erdosproblems.com/396), including an unconditional estimate. See [later work on the two general existence questions](README.md). The hypothesis of the earlier [transfer theorem](dilation-transfer.md) is **not** used. See the [checks and scope](group-audit.md).

## The relative bound

Let $`k,L\ge2`$ be fixed integers. Write $`B(m)=\binom{2m}m`$, $`A_k(n)=\prod_{i=1}^k(n+i)`$, and let $`S(m)`$ indicate $`P^+(m)\le m^{1/L}`$, with $`P^+`$ the largest prime factor. Put

```math
Z(n)=\prod_{i=1}^k S(n+i).
```

Let $`E(n)`$ indicate the conjunction of

```math
\begin{gathered}
 n+i\mid B(n+i) \qquad (1\le i\le k),

\\ ((n+k)!)^2\mid(2n)!,\qquad A_k(n)\mid B(n+k).
\end{gathered}
```

Write $`\mathbb E_{Y,X}`$ for averaging on $`Y\lt n\le X`$ with weights $`1/n`$ normalized to sum to one. **Unconditionally**, as $`X/Y\to\infty`$ with $`Y\ge1`$,

```math
\mathbb E_{Y,X}ZE
\ge\left(1-k(L+1)2^{1-L}\right)\mathbb E_{Y,X}Z-o(1).
\tag{1}
```

In particular, for each $`k`$ choose just one $`L`$ with $`k(L+1)2^{1-L}<1`$. Positive **upper logarithmic density** of these smooth blocks suffices for infinitely many solutions to the corresponding divisibilities. Even positivity along some windows with ratio tending to infinity suffices. No independence of smoothness events, prescribed value of the density or smoothness hypothesis for additional shifts is required. Positive lower natural density of the smooth blocks also implies positive lower natural density of the simultaneous successes. Indeed the former gives a uniform positive lower bound on all such logarithmic windows by partial summation, and the converse implication for the successes follows by the window argument at the end of the [pair theorem](pair-density.md).

Subsequent work supplies this smooth-block input even in ordinary density. See the [source comparison for longer runs](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-727-governor-pairs/README.md#longer-runs). The existence of arbitrarily long smooth blocks alone gives no positive lower bound for the right side in (1). In particular [Balog and Wooley's construction](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf) does not supply the density input.

## One-site digit uniformity under stable constraints

Here is the new estimate. For a stable indicator $`F`$ in the sense of the [slope argument](stable-slopes.md), a finite set $`J`$ of nonzero integers and any fixed stable function $`V`$ bounded by one, take

```math
Q(m)=\{q\ \mathrm{prime}:q\mid m,\ m^a\lt q\le m^b\},
\qquad
\theta_q(m)=\sum_{h=2}^d l_h\,m/q^h
```

where $`0\lt a\lt b<1/d`$ and the integers $`l_2,\ldots,l_d`$ are not all zero. Stability of $`V`$ here means $`V(pm)=V(m)`$ outside a set of natural density zero for each fixed prime $`p`$. Then

```math
\mathbb E_{Y,X} V(m)\prod_{j\in J}F(m+j)
          \sum_{q\in Q(m)} e(\theta_q(m))=o(1),
\qquad e(x)=\exp(2\pi i x).
\tag{2}
```

Take a subsequence with convergent process for $`F`$. This is enough because every sequence of windows has such a subsequence, including one along which the left side stays away from zero if (2) fails. No convergence of a process including the marks is needed.

Let $`R_B=\sum_{p\le B}1/p`$ over primes. Insert $`\sum_{p\le B}\mathbf{1}_{p\mid m}/R_B`$ in (2). In limiting upper absolute value the error is $`O_a(R_B^{-1/2})`$. Indeed $`|Q(m)|\le 1/a`$ and for fixed $`B`$ the residue distribution tends to uniform, so the unnormalized count has variance at most $`R_B`$. Substitute $`m=pt`$. Stability of $`V,Q`$ and the bounded cost of moving the logarithmic endpoints for fixed $`B`$ give, up to $`o(1)`$,

```math
\frac1{R_B}\mathbb E_{Y,X}
 V(t)\sum_{q\in Q(t)}
 \sum_{p\le B}\frac{Y_p(t)}p e(p\theta_q(t)),
\qquad
Y_p(t)=\prod_{j\in J} F(pt+j).
\tag{3}
```

The [elementary estimates](dilation-transfer.md) justify stability of $`Q`$, its mean $`\log(b/a)`$, and unweighted cancellation at each fixed nonzero multiple of $`\theta`$ used below. Ordinary density-zero errors and these ordinary limits pass to all our windows by partial summation.

Fix $`\epsilon>0`$ small. Retain the good primes and the modulus $`D`$ from the [grouped moment estimate](grouped-slopes.md) at tolerance $`\epsilon`$. The discarded primes cost $`o(1)`$ as $`B\to\infty`$ by their reciprocal sum. On each dyadic block $`[P,2P)`$, including a possibly incomplete last block, split $`Y_p`$ into its empirical mean within the class modulo $`D`$ and its centered part. In case $`J`$ is empty use just the constant one with $`D=1`$.

For the centered part the limiting upper bound on a block before division by $`R_B`$ is

```math
O_a\left(\frac{\epsilon^{1/4}}{\log P}\right)+O_{a,D}(P^{-1/4})
```

for all sufficiently large blocks by (3) of the grouped estimate. The supremum over the phase is a function of finitely many binary coordinates for fixed $`P`$, so the process bound applies to the finite-window limit. Finitely many small blocks are immaterial.

For the means take one class $`I`$ in a block. Its common coefficient is bounded by one, even though it may depend on all the data at $`t`$. Cauchy–Schwarz in $`(t,q)`$ and the unweighted phase estimate give a limiting upper bound

```math
\log(b/a)\left(\sum_{p\in I}p^{-2}\right)^{1/2}
\le O_a(P^{-1/2}).
```

In the squared sum, each cross term has frequency $`p-p'\ne0`$ and vanishes in the limit for fixed block. There are at most $`D`$ classes per block, so this contribution is summable over dyadic blocks for fixed $`D`$. Thus after division by $`R_B\sim\log\log B`$ and passage to $`B\to\infty`$, only $`O_a(\epsilon^{1/4})`$ remains. Let $`\epsilon`$ decrease to zero. This proves (2).

## Replacing the carry boxes

Take $`m=n+i`$, $`F=V=S`$ and $`J=\{s-i:1\le s\le k,\ s\ne i\}`$. For fixed $`d\ge L`$ consider

```math
m^{1/(d+1)}\lt q\le m^{1/d},\qquad q\mid m.
```

When $`q^2\nmid m`$, failure of $`q\mid B(m)`$ requires all the fractional parts $`\{m/q^h\}`$ for $`2\le h\le d`$ to be below $`1/2`$, by Legendre's formula. In the $`Z`$-weighted mean of the sum over these primes, the indicator of this box may be replaced by $`2^{1-d}`$ at cost $`o(1)`$. Indeed (2) removes every nonconstant Fourier mode after lowering the upper exponent slightly. The weighted masses are bounded, so continuous upper and lower approximation to the box works even when the masses do not converge. The omitted unweighted mass tends to zero as the upper exponent is restored, by the mean for $`Q`$.

For fixed $`m`$ the replacement weights over all these bands sum to at most $`(L+1)2^{1-L}`$, since each is at most that constant times $`\log q/\log m`$. Therefore the mean loss at site $`i`$ in bands $`L\le d\le H`$ is at most

```math
(L+1)2^{1-L}\mathbb E_{Y,X} Z +o_H(1)
```

for the simple prime factors. The [small-prime estimates](dilation-transfer.md) bound the remaining very small prime failures by $`O((2/3)^H)`$ in limiting upper mean. They also remove fixed primes and repeated primes above a growing cutoff. There are no primes above the smoothness threshold on $`Z=1`$. Sum over $`i`$, then send $`H`$ to infinity. For $`q>2k`$ the endpoint identities there transfer simultaneous governorship to the last two tests in $`E`$. For $`q\le2k`$ both tests hold off sets of natural density zero. This proves (1).
