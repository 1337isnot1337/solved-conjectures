# An upper bound for the normalized sieve gaps

> **Archive update, 26 December 2026.** [Both questions are resolved externally](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1101-good-sieve-sequences/README.md). Statements about open problems and proof status below describe this earlier investigation.

[Problem page](README.md) · [Permutation lower bound](PERMUTATIONS.md) · [Source comparison and audit](permutation-review.md) · [Integer checks](check_crossing.py)

## Result

Use the notation $`G(x), D, t_x`$ of the [problem](https://www.erdosproblems.com/1101). In the model of [Theorem 1](PERMUTATIONS.md), now assume that the choices in different blocks are independent. For the full prime pools and every fixed $C>2$,

```math
 \boxed{\quad
 1+\frac{1}{192 C-1}
 \ \le\ \limsup_{x\to\infty}\frac{D G(x)}{t_x}
 \ \le\ 1+\frac{1}{C-2}\quad}
 \tag{1}
```

almost surely. The same bounds hold for the [earlier dyadic construction](PROOF.md) with constant exponent $C>2$. Thus the excess over one has order $`1/C`$ as $C$ grows. In particular, the numerical upper bound and range of the earlier positive result can both be improved.

The lower bound follows from the permutation argument with $`\beta=0`$. The new upper bound comes from stopping a count of divisors precisely before their product first exceeds the allowed range of starting points. Up to that step we can count the starts by the Chinese remainder theorem. After that step every additional prime must be large. This avoids paying for the number of prime divisors at each position throughout the entire count.

## A general upper bound

**Theorem.** Let $`\mathcal U`$ be a random set of primes. Suppose that almost surely its increasing enumeration satisfies $`u_i=i^{C+o(1)}`$. Suppose there is a real $`0\le\beta\lt C-2`$ such that, for every sufficiently small $`\lambda>0`$, with

```math
 \sigma_\lambda=1-\frac{1+\beta}{C}-\lambda,
```

and all finite sets $T$ of sufficiently large primes,

```math
 \Pr(T\subseteq\mathcal U)\le \prod_{p\in T}p^{-\sigma_\lambda}.
 \tag{2}
```

The lower cutoff for the primes may depend on $`\lambda`$, uniformly in $T$. Then almost surely

```math
 \limsup_{x\to\infty}\frac{D G(x)}{t_x}\le\frac{C-1}{C-\beta-2}.
 \tag{3}
```

On the same event (3) holds simultaneously for **every** subsequence that retains the growth law $`u_i=i^{C+o(1)}`$, with its own density, gaps and prefix products.

In the prime model of [Theorem 1](PERMUTATIONS.md) a block chooses $m$ primes uniformly out of a prescribed pool of size $`L\ge m^{C-\beta+o(1)}`$. Any $b$ specified primes in that pool have probability at most $`(m/L)^b`$ of joint inclusion by sampling without replacement. Since each prime in it is $`m^{C+o(1)}`$, independence between blocks gives (2). For the construction in [Section 2 of the earlier note](PROOF.md), the number chosen from $`[2^j,2^{j+1})`$ is at most $`2^{j/C}`$ out of $`2^{j+o(j)}`$ by the prime number theorem, giving (2) with $`\beta=0`$. In both cases the growth law holds for every outcome, so (3) proves the asserted upper bounds.

## Proof by stopping at the product threshold

Fix a positive integer $H$ and a real

```math
 s>\frac{C-1}{C-\beta-2}>1 .
```

For integers $t$ tending to infinity put

```math
 X=t^{(C+\lambda)t},\qquad Y=t^{C-\lambda},\qquad r=\lceil st\rceil .
```

Take $`\lambda>0`$ sufficiently small that $`\sigma=\sigma_\lambda>0`$ and $`s>(C+\lambda)/(C-\lambda)`$. We will further decrease this fixed parameter below.

Consider the event that some integer $`1\le n\le X`$ has **at least $r$ distinct primes** from $`\mathcal U\cap[Y,\infty)`$ dividing one or more of

```math
 n+1,\ldots,n+Ht .
```

Select any $r$ such primes and sort them increasingly. Their product exceeds $X$. If the last initial segment with product at most $X$ has length $d$ (possibly zero), then

```math
 0\le d\le\frac{C+\lambda}{C-\lambda}t,\qquad
 p_{d+1}>X^{1/(d+1)} .
 \tag{4}
```

The latter follows because every factor of the first product exceeding $X$ is at most $`p_{d+1}`$.

For each fixed $d$, sum first over the unordered set of the first $d$ primes, with product $`Q\le X`$. Assigning one position to each gives at most $`(Ht)^d`$ choices. Even when two assigned positions agree, each assignment specifies a single residue for $n$ modulo $Q$, giving at most $`2X/Q`$ starts. For each of these starts the number of candidate primes dividing any of the $Ht$ integers is at most

```math
 B=Ht\log_2(2X)=t^{2+o(1)},
```

by bounding the number of distinct prime factors of each integer. Use (4) on each of the last $`r-d`$ primes. For a fixed choice of the two disjoint sets of primes, apply the joint bound (2) to their union. Summing these nonnegative bounds, we get at most

```math
 2X\frac{(Ht)^d}{d!}
 \left(\sum_{p\ge Y} p^{-1-\sigma}\right)^d
 \frac{\left(BX^{-\sigma/(d+1)}\right)^{r-d}}{(r-d)!}.
 \tag{5}
```

The sum in parentheses is over primes. In the first count we used that a sum of products over unordered sets is at most the corresponding power sum divided by $d!$. The same counting principle for the remaining primes gives $`B^{r-d}/(r-d)!`$. In (5) the condition $`Q\le X`$ is discarded only after using it to count starts. We never condition the probability of selecting a prime on having selected another prime.

### The exponent

Bound the prime sum by $`O_\sigma(Y^{-\sigma})`$. Use $`\log(k!)=k\log t+O_s(t)`$ uniformly for $`0\le k\le r`$, including $k=0$. Set $`y=(d+1)/t`$ and put

```math
 a_\lambda=(C-\lambda)\sigma,\qquad b_\lambda=(C+\lambda)\sigma .
```

After taking logarithms and dividing by $`t\log t`$, (5) is at most

```math
 C+\lambda-a_\lambda y+(s-y)(1-b_\lambda/y)+o(1).
 \tag{6}
```

For clarity, the negative term from the last prime threshold before replacing $`r/t`$ and $`d/t`$ is $`-(r-d)b_\lambda/(ty)`$. Using $`(r-d)/t\ge s-y`$ here gives an upper bound without any loss from $`1/y`$ near zero. The other replacements cost $`O(1/t)`$.

At $`\lambda=0`$, set $`a=C-1-\beta>1`$, so that $`a_0=b_0=a`$. The derivative of the main expression in (6) with respect to $y$ is

```math
 -a_\lambda-1+b_\lambda s/y^2 .
```

At zero parameter it is strictly positive throughout $`0\lt y\le1`$ because $`s>(C-1)/(a-1)\ge a/(a-1)>(a+1)/a`$. At $y=1$ the expression itself is

```math
 C-1-(a-1)s\lt0 .
```

By continuity, for small fixed positive $`\lambda`$ both strict inequalities still hold at $`y=(C+\lambda)/(C-\lambda)`$ and just beyond. The derivative only increases as $y$ decreases. Thus the bound in (6) is uniformly negative throughout the range in (4) for large $t$. Summing over $`O(t)`$ values of $d$ gives probability $`\le t^{-ct}`$ for a fixed $c>0$.

### From a prime count to a gap bound

By Borel–Cantelli the event under consideration occurs only finitely often. We can impose this simultaneously for all integers $H$ and all rational $s$ above the threshold, choosing a suitable $`\lambda`$ for each pair. Fix an outcome satisfying these conclusions and the growth law. Work with the whole sequence or any subsequence as in the theorem.

For a contradiction suppose the normalized limsup is greater than the bound in (3). Choose rationals $`s\lt s'`$ strictly between the bound and this limsup. For arbitrarily large $x$, with $`t=t_x`$, there is a gap starting at $`n<x`$ of length greater than $`s't/D`$. Take $`H>s'/D`$ and the corresponding parameter $`\lambda`$. The growth law implies $`n\lt x\lt P_{t+1}\le X`$ for large $t$ and that only $o(t)$ terms of the sequence are less than $Y$. Indeed, eventually $`u_i\ge i^{C-\lambda/2}`$, so the latter count is $`O(1+Y^{1/(C-\lambda/2)})`$.

Take a fixed prefix of length $j$ such that $`H\sum_{i>j}1/u_i\lt(s'-s)/3`$. Of the first $`\lfloor s't/D\rfloor`$ positions after $n$, at least $`s't-O_j(1)`$ are left after sieving by this prefix, by periodicity and the fact that the prefix density is at least $D$. Each remaining modulus hits at most $`1+Ht/u_i`$ positions. Hence at least

```math
 s't-O_j(1)-Ht\sum_{i>j}1/u_i-o(t)\ge\lceil st\rceil
```

distinct primes of size at least $Y$ must hit the window. This contradicts the simultaneous exclusion above. The argument uses only the prime count for the original set and the growth condition for the chosen subsequence. This proves (3).

[Checks and scope](permutation-review.md) · [Reproducible tests](check_crossing.py). Cinna Davis with OpenAI Codex, 12 December 2026. Author checks only. The polynomial existence question remains open.
