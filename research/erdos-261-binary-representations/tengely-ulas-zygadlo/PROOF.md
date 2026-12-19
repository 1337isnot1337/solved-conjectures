# The last index and the number of solutions of the Erdős–Graham equation

Let $`N(k)`$ count the solutions in positive integers of

```math
\frac n{2^n}=\sum_{i=1}^k\frac{a_i}{2^{a_i}},
\qquad k\ge 2,\qquad a_1\lt\cdots\lt a_k .
```

Write $`M=a_k`$. Every index exceeds $`n`$. Indeed, $`t/2^t`$ is nonincreasing for positive integers, and any one term is strictly smaller than the sum. Thus $`M\ge n+k`$. We call a solution consecutive if equality holds.

We prove [Tengely, Ulas and Zygadło, Conjecture 3.3](https://arxiv.org/pdf/2008.01501v1#page=8), which asks whether the upper limit of the counts is infinite. We obtain a quantitative result in every arithmetic progression, using only solutions that skip one index. We then determine how far consecutive and nonconsecutive solutions can reach for fixed $`k`$.

## 1. Every solution omitting one index

The finite tail identity used throughout is

```math
 \sum_{s=1}^{v}(n+s)2^{-s}=n+2-(n+v+2)2^{-v}.
```

It follows by telescoping. In particular there is exactly one consecutive solution for every $`k`$, with starting integer $`n=2^{k+1}-k-2`$.

Here we use the [November 28 one-omission construction](https://github.com/1337isnot1337/solved-conjectures/blob/a20b6adc35040d411a6a977eeb2e57267895d4d8/research/erdos-261-binary-representations/fixed-term-multiplicity.md) and determine all the possibilities for it.

Let $`J(k)`$ count solutions with $`M=n+k+1`$. Put $`m=k+1`$ and omit $`n+m-j`$ for some $`1\le j\le k`$. The tail identity gives the necessary and sufficient equation

```math
 n+m=\frac{2^{k+2}-2+j2^j}{2^j+1}.
```

The resulting $`n`$ is positive whenever integral. Indeed, as a function of $`k\ge j`$, the right side minus $`k+1`$ increases strictly and begins at $`3-(j+6)/(2^j+1)>0`$. Integrality is equivalent to

```math
 2^{k+2}\equiv j+2 \pmod{2^j+1}.
```

There are exactly the following possibilities, always subject to $`j\le k`$.

1. $`j=3`$ and $`k\equiv3\pmod 6`$.
2. $`j=2^h-2`$ with $`h\ge2`$ and $`k\equiv h-2\pmod{2j}`$.

Indeed, the powers of 2 modulo $`2^j+1`$ cycle through $`2^e`$ and then $`-2^e`$ for $`0\le e\lt j`$. The two lists have disjoint positive representatives, with every representative in the second list at $`2^{j-1}+1`$ or higher. For $`j\ge4`$ the target $`j+2`$ lies below this threshold, so it must be a positive power of two in the first list. Direct reduction for $`j=1,2,3`$ gives no solution, the second rule with $`h=2`$, and the first rule, respectively.

Each admissible choice contributes one solution. Distinct choices even give distinct $`n`$, since two omissions from the same interval would have to remove equal weights, impossible for distinct indices at least two.

## 2. Quantitative multiplicity in every progression

**Theorem.** In every fixed arithmetic progression $`k\equiv b\pmod L`$ with $`L\ge1`$, there are arbitrarily large $`k`$ with

```math
 N(k)\ge 1+J(k)\ge 1+c_L\sqrt{\frac{\log k}{\log\log k}}
```

for some $`c_L>0`$. In fact for each positive integer $`r`$ there is a subprogression of modulus at most $`\exp(C_L r^2\log(2r))`$ on which $`J(k)\ge r`$ beyond a finite initial segment. In particular Conjecture 3.3 holds.

**Proof.** We use only the elementary lower bound $`\pi(y)\gg y/\log y`$ for primes. For example, $`4^s/(2s+1)\le\binom{2s}{s}\le(2s)^{\pi(2s)}`$, since the exponent of a prime in the middle coefficient is a sum of at most $`\lfloor\log_p(2s)\rfloor`$ terms, each at most one.

Choose enough primes up to $`C'_L r\log(2r)`$, excluding prime factors of $`L`$, that at least $`4(2^L-1)r`$ lie in one residue class $`u`$ modulo $`L`$. This follows by the preceding estimate and the pigeonhole principle with $`C'_L`$ sufficiently large. Choose $`1\le d\le L`$ with $`du\equiv b+1\pmod L`$. A second pigeonhole step gives $`r`$ distinct primes from this class congruent to each other modulo $`4(2^d-1)`$.

For each chosen prime $`p`$, take $`h=dp+1`$. Rule 2 asks for

```math
 k\equiv dp-1\pmod{4(2^{dp}-1)}.
```

The new residues agree with $`b`$ modulo $`L`$. The gcd of two distinct new moduli is $`4(2^d-1)`$ by the Euclidean algorithm on exponents, and the chosen residues agree modulo that gcd. The generalized Chinese remainder theorem therefore gives a common progression. Its modulus $`Q`$, the least common multiple, satisfies

```math
 \log Q\le \log L+\sum_p\bigl(\log 4+dp\log 2\bigr)
 \le C_L r^2\log(2r).
```

Every $`k\ge Q`$ in it meets the size conditions since each new modulus is twice its associated $`j`$. Take the representative in $`[Q,2Q)`$. These representatives tend to infinity with $`r`$, since $`Q`$ dominates the largest new modulus. The function $`z/\log z`$ increases for $`z>e`$, so the bound on $`\log(2Q)`$ gives $`\log k/\log\log k=O_L(r^2)`$. The consecutive solution is additional. ∎

## 3. The sharp bound in terms of the number of summands

**Theorem.** For every $`k\ge2`$ the maximum of $`M`$ is $`2^{k+1}-2`$. Only the consecutive solution attains it. For $`k\ge4`$, every nonconsecutive solution satisfies

```math
 M\le B_k=\frac{2^{k+2}+6}{5}.
```

Equality in this second bound occurs exactly when $`4\mid k`$, with all indices from $`n+1`$ through $`n+k+1`$ except $`n+k-1`$, and $`n=B_k-k-1`$.

**Proof.** The consecutive solution from Section 1 is the Borwein–Loring family recalled in Remark 2.2 of the source.

For $`2\le k\le7`$, the complete lists in [Theorem 2.5, p. 450](https://ruj.uj.edu.pl/server/api/core/bitstreams/4ede9b25-d083-4c9c-845c-4f1364790391/content#page=6) give respectively no nonconsecutive solution, then nonconsecutive maxima $`8,14,22,32,32`$. For $`k=4`$ only $`(n;a_1,a_2,a_3,a_4)=(9;10,11,13,14)`$ attains 14. This proves the stated small cases. We give an independent finite check in the [verification notes](REVIEW.md).

Assume now that $`k\ge8`$ and the solution is nonconsecutive. Two estimates separate the late and early omissions.

**A gap estimate.** Set $`a_0=n`$. After multiplying by $`2^{a_{i-1}}`$ and subtracting the first $`i-1`$ terms, the remaining sum is a positive integer. Hence

```math
 1\le \sum_{s=i}^k a_s2^{a_{i-1}-a_s}
 \lt 2M\,2^{a_{i-1}-a_i}.
```

The last gap satisfies the stronger $`2^{a_k-a_{k-1}}\le M`$. Summing the logarithmic bounds over all gaps or just the last two gives

```math
 M-n\lt k\log_2(2M)-1,\qquad
 M-a_{k-2}\lt 2\log_2 M+1.
```

**A forced omission.** The first $`k-1`$ terms cannot all be consecutive starting at $`n+1`$. Otherwise, writing $`M=n+k+h`$ with $`h\ge1`$, the tail identity would give

```math
 (2^{h+1}-1)(n+k+1)=2^{k+h+1}+h-1 .
```

Modulo the factor on the left the right side is congruent to $`2^e+h-1`$ with $`e`$ the remainder of $`k`$ modulo $`h+1`$. This is positive and at most $`2^h+h-1\lt 2^{h+1}-1`$, an impossibility.

Let $`j\le k-1`$ be the first omitted offset. Suppose for contradiction or equality analysis that $`M\ge B_k`$. Both $`x-k\log_2(2x)`$ and $`x-2\log_2 x`$ increase on $`x\ge B_k`$, by differentiation, and $`B_k\lt2^k`$.

If $`j\le k-2`$, the omitted weight is strictly less than the total omitted weight, which is 2 after scaling by $`2^n`$. Thus $`n\lt 2^{j+1}-j\le2^{k-1}-k+2`$. By the first gap estimate,

```math
B_k-k(k+1)\lt M-k\log_2(2M)\lt 2^{k-1}-k+1.
```

This contradicts $`3\cdot 2^k/10>k^2+1`$ for $`k\ge8`$.

If $`j=k-1`$, write $`x=n+k`$. The first $`k-2`$ indices are consecutive, and the last two are at least $`x,x+1`$. If $`M\ge x+2`$, use $`x,x+2`$ in their place to bound the sum from above. The tail identity yields

```math
n\le n+2-\frac{x}{2^{k-2}}+\frac{x}{2^k}+\frac{x+2}{2^{k+2}},
\qquad x\le\frac{2^{k+3}+2}{11}.
```

Now $`a_{k-2}=x-2`$. The second gap estimate gives

```math
B_k-2k\lt M-2\log_2 M\lt x-1\le\frac{2^{k+3}+2}{11}-1,
```

contradicting $`4\cdot 2^k/55>2k`$ for $`k\ge8`$.

Both numerical inequalities hold at eight and persist by doubling. The only remaining option is to end with $`x,x+1`$. Substituting these two terms gives $`5x=2^{k+2}+1`$, so $`M=B_k`$. This yields an integer exactly when $`4\mid k`$ because 2 has order four modulo 5. Conversely the indicated pattern then satisfies the identity with positive $`n`$. Finally $`B_k\lt2^{k+1}-2`$ in the stated range. This proves the theorem. ∎

These arguments concern a fixed number of terms with the starting integer allowed to vary. They give neither existence for every prescribed $`n`$ nor a rational with continuum many infinite representations, the remaining questions in [Erdős 261](https://www.erdosproblems.com/261).
