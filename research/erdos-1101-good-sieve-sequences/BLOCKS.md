# A growth dichotomy for arbitrary sparse dyadic prime blocks

> **Archive update, 26 December 2026.** The [external result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1101-good-sieve-sequences/README.md) settles the near-linear case. The numerical random estimate below retains its original hypotheses.

[Problem](README.md) · [Permutation theorem](PERMUTATIONS.md) · [Upper bound at fixed growth](CROSSING.md) · [Sources and checks](permutation-review.md)

For each $j\ge1$, choose a prescribed number $`m_j\ge0`$ of distinct primes uniformly in $`[2^j,2^{j+1})`$, independently between blocks. The counts may vanish on arbitrarily long intervals, are feasible, and have infinite sum. Write $`u_1\lt u_2\lt\cdots`$ for the resulting primes. Assume $`\sum_j m_j2^{-j}\lt\infty`$, which is equivalent to convergence of the reciprocal sum in every outcome.

Set

```math
 B_i=\min\{j:\sum_{k\le j}m_k\ge i\},\qquad
 R_i=\frac{B_i\log 2}{\log i}\quad(i\ge2).
```

Thus $`\log u_i/\log i=R_i+O(1/\log i)`$ and $`\liminf R_i\ge1`$. Both sequences $`B_i,R_i`$ are deterministic.

**Theorem.**

1. If $`R_i\to\infty`$, the resulting sequence is almost surely good.
2. If $`\liminf R_i\lt\infty`$ and $`\limsup R_i>1`$, the resulting sequence is almost surely not good. More precisely there exists a fixed $C>1$ for which almost surely

```math
 \limsup_{x\to\infty}\frac{D G(x)}{t_x}
 \ \ge\ \frac{C}{C-\min(1,C-1)/192}.
```

The random lower bound uses $`\limsup R_i>1`$ and only the marginal uniform block laws. It requires no regular variation of the counts or growth exponent. The [external growth theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1101-good-sieve-sequences/README.md) now supplies the qualitative negative direction in full. If $`\liminf R_i<\infty`$, every realization has a bounded exponent along some infinite subsequence, including the case $`R_i\to1`$, and therefore fails goodness.

## The positive direction

Let $`T(j)=\sum_{k\le j}m_k`$. Superpolynomial growth implies $`T(j)=2^{o(j)}`$. Indeed $`B_{T(j)}\le j`$ when $`T(j)\ge1`$, and $`T(j)\to\infty`$. The prime number theorem thus bounds the inclusion probability of any prime $p$ in block $j$ by $`p^{-1+o(1)}`$. For any fixed $`0\lt\epsilon\lt1`$, sampling without replacement inside each block and independence between blocks give

```math
 \Pr(S\subseteq\{u_1,u_2,\ldots\})\le K_\epsilon
        \left(\prod_{p\in S}p\right)^{-1+\epsilon}
 \tag{1}
```

for every finite set of primes $S$. A single constant absorbs all primes in the finitely many exceptional initial blocks.

For fixed $`s>1`$ and integer $H\ge1$ take

```math
 r=\lceil st\rceil,\qquad X=2^{\sum_{i\le t+1}(B_i+1)}.
```

We have $`P_{t+1}\le X`$ and $`\log X/(t\log t)\to\infty`$ by the last half of the sum. For any start $`1\le n\le X`$ there are at most $`Ht\log_2(2X)`$ candidate primes dividing at least one of $`n+1,\ldots,n+Ht`$ for large $t$. If a set of $r$ candidates can be selected, its product is at least $`2^{\sum_{i\le r}B_i}`$ since the prime of rank $i$ in the set cannot precede the selected prime of rank $i$. In particular, by monotonicity of $`B_i`$, its log product is at least

```math
 \frac{r}{t+1}\big(\log X-(t+1)\log2\big)
       =(s+o(1))\log X .
```

Summing (1) over starts and possible sets of $r$ candidate primes, omitting impossible sets, bounds the probability of any such hit by

```math
 X\big(Ht\log_2(2X)\big)^r K_\epsilon X^{-(1-\epsilon)(s+o(1))}
   = X^{1-(1-\epsilon)s+o(1)} .
```

For the equality write $`z=\log X/t`$. Then $`z/\log t\to\infty`$ and $`(\log t+\log z)/z\to0`$. Choosing $`(1-\epsilon)s>1`$ makes the bound summable. Apply Borel–Cantelli simultaneously for rational $`s>1`$ and positive integers $H$.

If the normalized limsup exceeds one, choose rational $`1\lt s\lt s'`$ below it and an integer $`H>s'/D`$. For arbitrarily large $`t=t_x`$ there is a survivor gap starting at $`n\lt x\le X`$ with length greater than $`s't/D`$. Sieve the first $`\lfloor s't/D\rfloor`$ positions after $n$ by a fixed prefix of length $a$. Periodicity leaves at least $`s't-O_a(1)`$ positions. Every further prime hits at most $`1+Ht/u_i`$ positions. Take $a$ so large that $`H\sum_{i>a}1/u_i\lt(s'-s)/2`$. We would need at least $r$ distinct primes to hit the window, a contradiction.

This is the certificate approach of [Peter Li](https://www.erdosproblems.com/forum/thread/1101), counting candidate prime divisors directly and using the monotonicity of the minimum possible log product. In particular it recovers the positive direction in the [earlier repository construction](PROOF.md) without a restriction on the rate of change of its growth function.

## The negative direction

We extract a sequence of indices $k$ and a fixed $C>1$ such that

```math
 R_k\to C,\qquad
 \inf_{\delta k\le i\le k} R_i\ge C-o_\delta(1)
 \quad\text{for every fixed }0\lt\delta\lt1.
 \tag{2}
```

If $`C=\liminf R_i>1`$ is finite, simply take a subsequence along that lower limit. If $`\liminf R_i=1`$, choose any finite $`1\lt C\lt\limsup R_i`$ and $`\nu>0`$ with $`C+\nu\lt\limsup R_i`$. Take arbitrarily large $n$ with $`R_n\ge C+\nu`$ and the first $k>n$ with $`R_k\le C`$. Since $`B_k\ge B_n`$ we have $`k\ge n^{1+\nu/C}`$. The previous index satisfies $`R_{k-1}>C`$ and $`B_k\ge B_{k-1}`$, giving $`R_k\to C`$. As $`n=o(k)`$, all the other indices in (2) eventually have $`R_i>C`$.

For those $k$, all primes at indices from $`\lceil k/2\rceil`$ through $k$ have sizes $`k^{C+o(1)}`$, uniformly. At most $`O(\log k)`$ dyadic blocks occur there. We need a block with enough primes to compare the cost to a prefix of similar length. We give that selection carefully.

Take $j$ to be a most frequent value of $`B_i`$ among those indices. Its block contains at least $`c k/\log k`$ primes for some $c>0$. Let $m$ be the largest multiple of four not exceeding its multiplicity in that half. Then $`m=k^{1+o(1)}`$ and the block scale is $`2^j=m^{C+o(1)}`$.

For every fixed $`0<b\le1`$ we have

```math
 \log P_{\lfloor bm\rfloor}\ge(Cb-o(1))m\log m .
 \tag{3}
```

In the first case above this uses $`R_i\ge C-o(1)`$ eventually. In the second case it uses $`n\le k^{C/(C+\nu)}=o(m)`$ and $`R_i\ge C-o(1)`$ from $n$ to $k$. In either case summing $`(C-o(1))\log i`$ proves (3), since the initial exceptional indices contribute $`o(m\log m)`$ to that sum. The bound $`m\gg k/\log k`$ is why merely knowing (2) for fixed $`\delta`$ would not by itself have been sufficient.

Choose $k$ along a deterministic subsequence with distinct selected blocks and $m$ at least doubling. In each such block order the chosen primes uniformly at random and take the first $m$. This gives a uniform list without replacement from the whole prime pool in that block. Apply [the finite permutation theorem](PERMUTATIONS.md) with $`\beta=0`$ and $`\kappa=\min(1,C-1)/192`$. By summability almost surely all these lists eventually have the asserted property. Their primes need not lie in the particular half of the indexing interval used to estimate the block size.

Fix a prefix with product $F$ and survivor density $`D_a`$. Eventually the blocks are beyond this prefix. As in [Section 6 of the permutation proof](PERMUTATIONS.md#6-converting-an-early-covering-into-a-normalized-gap), take the first $m$ positive prefix survivors as offsets. With $M$ the selected list product we get

```math
 x=2FMm^{-\kappa m},\qquad
 G(x)\ge m/D_a+O_F(1),\qquad
 \log x=(C-\kappa+o(1))m\log m .
```

By (3) with any fixed $`1-\kappa/C\lt b\le1`$, eventually $`P_{\lfloor bm\rfloor}>x`$. Hence $`\limsup t_x/m\le1-\kappa/C`$ along these values of $x$. Letting the fixed prefix grow proves the claimed bound. The conclusion concerns the original prime set alone, so the auxiliary uniform orderings can be forgotten.

## Envelopes

For any prescribed $`\psi(i)\to\infty`$, choose an eventually nondecreasing $`h_i\to\infty`$ with $`2\le h_i\le\psi(i)-1`$ for all sufficiently large $i$, for example by taking a tail infimum there. Prescribe $`B_i=\lceil h_i\log_2 i\rceil`$ for those indices. The values are nondecreasing, and at most $`2^{j/2}`$ indices request block $j$, less than its prime count for all large $j$. Choose the starting index so large that this applies and all earlier indices can be placed in that first requested block. Indeed the total number of indices through that block is also at most $`2^{j/2}`$ by the last requested index. Thus these counts are feasible. The reciprocal sum converges and every outcome satisfies $`u_i\le 4i^{h_i}\le i^{\psi(i)}`$ eventually. The first part of the theorem supplies goodness almost surely.

Cinna Davis with OpenAI Codex, 12 December 2026. Written argument with author checks only. [Scope and comparison](permutation-review.md).
