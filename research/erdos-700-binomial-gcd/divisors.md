# The Erdős–Szekeres bound among divisors of every large integer

**Partial result for [Erdős 700(iii)](https://www.erdosproblems.com/700), 12 December 2026.** For a composite integer $m$ put

```math
 D_m(k)=\frac{m}{\gcd(m,\binom mk)},\qquad
 D(m)=\max_{1\lt k\le m/2}D_m(k).
```

The [last question of Erdős and Szekeres after (9)](https://static.renyi.hu/~p_erdos/1978-46.pdf#page=3) asks if $`D(n)\gg_A(\log n)^A`$ for every fixed $A\gt0$ and every composite $n$. Write $L=\log n$. Deleting a prime $q$ means passing from $n$ to $n/q$, removing one copy even if the prime occurs repeatedly.

## Results

**One deletion.** Given $A\gt0$, there is $\xi\gt0$ such that for every sufficiently large composite $n$ with $`D(n)\le L^{1+\xi}`$, all but $`O_A(L^{1-\xi})`$ of the distinct primes $q\mid n$ give

```math
 D(n/q)\ge L^A.
```

There are $`\gg_A L/\log L`$ choices. In particular, taking $A=2$ gives an absolute $\xi\gt0$ such that every sufficiently large composite $n$ either satisfies $`D(n)>L^{1+\xi}`$ or has this improvement on a divisor obtained by deleting a single prime.

**A bounded number of deletions for arbitrary powers.** Given $A\gt0$, there are a positive integer $r_0$ and $c\gt0$ such that for every sufficiently large composite $n$ with $`D(n)\le L^A`$, a proportion at least $`1-L^{-c}`$ of the squarefree divisors $d$ of $n$ with exactly $r_0$ prime factors give

```math
 D(n/d)\ge L^A.
```

In particular one can attain this power on $n$ itself or after dividing by some $`d\le L^{Ar_0}`$.

**Uniform bound at many divisor sizes.** Fix $A\gt0$, $b\ge1$, $`0\lt\alpha,\epsilon\lt1`$. Suppose every exact prime power in $n$ is at most $L^b$. Write $H=\omega(n)$ for the number of distinct prime divisors. There are constants $r_0,c\gt0$ depending only on the four parameters such that for all sufficiently large $n$ and every integer $`r_0\le r\le H-L^\alpha`$, the fraction of $r$-element sets $T$ of distinct prime divisors of $n$ for which

```math
 D\left(n\Big/\prod_{q\in T}q\right)\lt L^A
```

is at most

```math
 L^{-c\min(r,H-r,L^{1-\epsilon})}.
 \tag{1}
```

In all three results the good divisors guaranteed by the proof even have at least $L^A$ different indices $k\le L^C$ attaining $`D_m(k)\ge L^A`$, for a fixed $C$ depending on the parameters. The powers are measured against the **original** $n$. This is uniform in the choice of its prime factors. It applies also at logarithmic smoothness, where the [earlier global counting bound](exceptional.md) gives no saving relative to the number of inputs.

The case of **zero deletions** remains open. Digit comparisons generally change when restoring a prime. Nothing here transfers the indices of a divisor to $n$.

## A digit test

Use the [simultaneous-index theorem](digits.md#many-bases-with-a-block-of-large-digits) of the earlier research on [issue #1450](https://github.com/1337isnot1337/solved-conjectures/issues/1450). Fix $A,b,\alpha$ as in the uniform bound. Take $t\ge2$ with $`\alpha t/2>A`$ and take $`\eta=\alpha/(3b)`$. For every possible starting position $`1\le e\le 2b/\alpha`$, take the block length and exponent from that theorem. Let $B$ be the maximum of the lengths, and $\delta$ half the minimum of the exponents and $1/2$. Take $`C=b(B+2b/\alpha)`$. Call a composite $m\mid n$ deficient if it has fewer than $L^A$ indices $`1\lt k\le\min(m/2,L^C)`$ with $`D_m(k)\ge L^A`$.

For $`p^e\parallel m`$ with $`L^{\alpha/2}\le p`$ and $p^e\le L^b$, say that $p$ passes the small-digit test if for **some** $`1\le j\le B`$,

```math
 0\lt (m/p^e\bmod p^j)\lt p^{j-\delta}.
 \tag{2}
```

Residues always use their least nonnegative representatives. The positive lower bound is automatic by exactness. If $m$ is deficient, **fewer than** $`L^{\alpha/2}`$ such primes can fail (2).

Indeed, otherwise one dyadic interval $[P,2P]$, starting the subdivision at $L^{\alpha/2}$, and one exponent $e$ give $`\gg L^{\alpha/2}/\log L`$ failing primes. Their number exceeds $P^\eta$ for large $n$. Failure means every digit of $m/p^e$ at positions $0,\ldots,B-1$ is at least $`p^{1-\delta}-1`$. By our choice of $\delta$, all those digits are at least the required power of $P$. The cited theorem gives one common index $k$ for a proportion tending to one of the ordered distinct $t$-tuples. It satisfies

```math
 1\lt k\le \min(m/2,P^{e+B}),\qquad
 D_m(k)\ge P^t\ge L^{\alpha t/2}.
```

Each such $k$ is divisible by every prime in its tuple, by Lucas's theorem at the units digit. As $`k\le P^{e+B}`$, at most $`(e+B)^t`$ tuples can use the same index. This gives $`\gg (L^{\alpha/2}/\log L)^t`$ different indices, a contradiction.

If $D(n)\le L^a$ for fixed $a\gt0$ and $n$ is a sufficiently large composite integer, each exact prime power in it is at most $L^a$. Indeed, the [single-component argument](digits.md#necessary-small-digits-on-a-putative-exceptional-sequence) gives $D(n)\ge p^e$ when $`p^e\parallel n`$ and $p^e\lt n$, while for prime powers it gives $`D(n)\ge\sqrt n`$. Thus the bounded-deletion result follows from the uniform bound with $`b=\max(1,A)`$, $`\alpha=\epsilon=1/2`$ and $r=r_0$. When the components are at most $L^b$ we have $`H\ge L/(b\log L)`$.

## One deletion by a short divisibility count

Use the digit test with $`b=2`$ and $`\alpha=1/2`$, and put $`\xi=\delta/16`$. Suppose $`D(n)\le L^{1+\xi}`$. Fix a prime $`p\mid n`$ with $p\ge L^{1/4}$, and write $`p^e\parallel n`$. For each $`1\le j\le B`$ put $`M=(n/p^e\bmod p^j)`$, so $`0\lt M\lt p^j`$.

Consider primes $`q\mid n`$, $q\ne p$, $q\ge L^{1/4}$ for which (2) holds for $`m=n/q`$ at this $p,j$. On putting $`u=(m/p^e\bmod p^j)`$ we obtain

```math
 qu=M+v p^j,\qquad
 0\le v\lt q p^{-\delta}\le L^{1+\xi-\delta/4}.
```

For each integer $v$ in this range, the positive integer on the right is at most $`L^{O_B(1)}`$, so it has $O_B(1)$ prime factors at least $`L^{1/4}`$. This bounds the number of possible $q$, even after summing over $j$, by $`O_B(L^{1-3\xi})`$.

Conversely every $q$ in this size range for which $n/q$ is deficient supplies at least $`H-1-2L^{1/4}\ge H/2`$ different test primes $p$. Count these ordered pairs in the two ways above and add the at most $L^{1/4}$ smaller primes $q$. This proves the first assertion.

## Sampling either side of a divisor

For (1) return to arbitrary $A,b,\alpha,\epsilon$. We use [Bourgain, Theorem 2, p. 351](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3) as in the [global estimate](exceptional.md#2-testing-many-digit-restrictions-at-once). Given

```math
 \gamma=\frac{\epsilon\alpha}{100b^2 B}
```

there are constants $\nu,\tau\gt0$ and a positive integer $R$ such that the following holds for every large modulus $Q$. Let $\mathcal A_i$ be $R$ sets of residues modulo $Q$. Require that for each $`Q_1\mid Q`$ with $`Q_1>Q^\nu`$ every fiber of every set modulo $Q_1$ contain a proportion strictly below $`Q_1^{-\gamma}`$. Then for $v$ coprime to $Q$ and independent uniform choices $`x_i\in\mathcal A_i`$ we have

```math
 \left|\mathbb E \exp\left(2\pi i v x_1\cdots x_R/Q\right)\right|\le Q^{-\tau}.
 \tag{3}
```

Set

```math
 s=\left\lfloor \min\left(\frac r{2R},\frac{H-r}{2R},L^{1-\epsilon}\right)\right\rfloor,
 \qquad h=\left\lfloor\frac{\alpha s}{16b}\right\rfloor .
```

Take $r_0$ so large that $s\ge32b/\alpha$ throughout for large $n$. Thus $`h\ge\alpha s/(32b)`$ and $s$ is at least a fixed positive multiple of the minimum in (1).

Sample a uniform $r$-set $T$ of prime divisors to delete, giving $m$. Select $s$ distinct test primes uniformly among the $H-r$ that were not deleted. If $m$ is deficient then all but at most $`2L^{\alpha/2}`$ of those $H-r$ primes are at least $`L^{\alpha/2}`$ and pass (2), by the digit test and the trivial count of smaller primes. Since $`H-r\ge L^\alpha`$ and $`s\le (H-r)/2`$, the conditional probability that **all** test primes are large and pass is at least $2^{-s}$ for large $n$.

Equivalently select the test primes first and choose $T$ uniformly from the rest. Fix the test primes, all large. Their exponents $e$ in $m$ are fixed at the exponents in $n$. We show that the probability that they all pass is bounded by $`L^{-c_1s}`$ for some fixed $c_1\gt0$. The following sampling order keeps a large pool of primes available even when $r$ is close to $H$.

- If $`r\le H/2`$, first choose $r-Rh$ deletions uniformly outside the tests. We will choose $Rh$ more deletions.
- If $`r>H/2`$, first choose $H-r-s-Rh$ additional retained primes uniformly outside the tests. We will choose $Rh$ more retained primes.

The counts are nonnegative by the choice of $s,h$. At least $H/3$ primes remain available since $s=o(H)$. Partition the available primes uniformly into $R$ labeled groups with sizes differing by at most one, then sample a uniform $h$-set from each group independently. By symmetry this gives the required uniform law, including when we sample the retained set. Condition on the first choices and the partition. Write $z_i$ for the product of the $`i`$th sample. For a test prime $p$ the residue in (2) is that of

```math
 (M_0/p^e)(z_1\cdots z_R)^\sigma,
 \qquad
 \sigma=\begin{cases}-1& r\le H/2,\\1& r>H/2.\end{cases}
```

Here $M_0$ is the integer obtained by the initial deletions in the first case. In the second case take $n$ divided by the product of all its distinct prime divisors, then multiply back the tests and the initially retained primes. In particular $M_0/p^e$ is a unit at $p$. Inverses of the $z_i$ are taken modulo the relevant prime powers.

## Bounding all the tests together

Choose a position $j_p$ for each test, at a cost of at most $B^s$ choices. Expand the interval indicator in (2) as a finite Fourier series modulo $p^{j_p}$. Its constant coefficient is at most $`p^{-\delta}\le L^{-\alpha\delta/2}`$. The sum of the absolute values of its coefficients is $`O_{b,B}(\log L)`$, by summing the geometric-series bound $`1/(2|u|)`$ for a nonzero frequency of least absolute representative $u$.

Terms with fewer than $s/2$ nonconstant factors therefore contribute in absolute value at most

```math
 2^s L^{-\alpha\delta s/4}\big(O_{b,B}(\log L)\big)^s.
```

In each remaining term combine the frequencies, including the multipliers $`M_0/p^e`$, over a reduced denominator $Q$. Each nonconstant factor contributes a positive power of its own test prime, with no cancellation by another prime. Hence

```math
 L^{\alpha s/4}\le Q\le L^{bBs}.
```

The exponential average is of the form (3), with $\mathcal A_i$ consisting of the residues of $`z_i^\sigma`$. These are distinct for different samples in the group, since $`z_i\le L^{bh}\lt Q`$ and factorization is unique. All are units at $Q$. Inversion preserves the size of every fiber up to permuting the residue labels.

For a divisor $`Q_1>Q^\nu`$ of $Q$, let

```math
 \ell=\min\left(h,\left\lfloor\frac{\log Q_1}{b\log L}\right\rfloor\right).
```

For the floor to give the required lower bound even when $r$ is constant, enlarge $r_0$ so that $`\nu\alpha s/4\ge2b`$. Then

```math
 \ell\ge \frac{\alpha\log Q_1}{32 b^2B\log L}.
```

Indeed the first candidate $h$ satisfies this by $`\log Q_1\le bBs\log L`$, and the second is at least half the quantity being rounded down. In a given fiber fix the smallest $h-\ell$ primes of the sample. The product of the rest is determined modulo $Q_1$ and belongs to $[1,Q_1]$, so the rest of the sample is determined. If the group has $N$ members, the fiber proportion is at most

```math
 \frac{\binom N{h-\ell}}{\binom Nh}
 \le\left(\frac h{N-h}\right)^\ell
 \le L^{-\epsilon\ell/2}\lt Q_1^{-\gamma}.
```

Here $`N\gg_R H\ge L/(b\log L)`$ in the sense of lower bounds up to a fixed constant, while $`h\le L^{1-\epsilon}`$. This verifies the required condition in every group.

Consequently all the remaining terms together contribute at most $`L^{-\alpha\tau s/4}(O_{b,B}(\log L))^s`$. Even after summing over $B^s$ position choices the bound is $`L^{-c_1s}`$ for a fixed $c_1\gt0$ and large $n$. Comparing with the conditional lower bound $2^{-s}$ proves (1) with a possibly smaller constant $c$. This completes the proof.

## Scope and checks

This argument uses the earlier simultaneous-index theorem on the same branch, the classical Lucas theorem and the cited general-modulus estimate. The [earlier audit](audit.md) and [12 December search](https://github.com/1337isnot1337/solved-conjectures/issues/1450#issuecomment-7647825901) concern the full pointwise problem. The present divisor statements are written partial results, with author checks only and no Lean verification.
