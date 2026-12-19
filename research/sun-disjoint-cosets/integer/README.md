# A small uncovered set in Sun’s disjoint congruence classes conjecture

**Written partial result, 12 December 2026.** [Research issue 1771](https://github.com/1337isnot1337/solved-conjectures/issues/1771) records the source and bounded prior-resolution screen. No independent review or Lean verification.

Let $k\ge2$ classes $`a_i\bmod m_i`$ of integers be pairwise disjoint. The positive moduli can repeat. Write

```math
 D=\max_{i\lt j}\gcd(m_i,m_j),\qquad
 e=\#\{i:m_i>D\},\qquad
 W=D\left(1-\sum_{i:\,m_i\le D}\frac1{m_i}\right).
```

Sun’s 2003 **Disjoint Congruence Classes Conjecture** says that $k\le D$. See [O’Bryant, Conjecture 1](https://arxiv.org/pdf/math/0604347#page=1), [Sun, Remark 1.5(a)](https://arxiv.org/pdf/math/0501451#page=7) and [Fornal and Sun, equation (1) and Theorem 1.1](https://arxiv.org/pdf/2607.24655v1#page=2) for the statement and a bound within a subpower factor. [Ke Xiang’s counterexample](https://doi.org/10.5281/zenodo.24818450) to the later arbitrary-group version uses a nonabelian group. The integer case remains separate.

**Theorem.** If at most one prime dividing the moduli is at most $2W$, then $e\le W$, and in particular $k\le D$. There is no limit on the number of other primes or on their exponents.

Indeed, $W\le D-(k-e)$. In any counterexample we have $W\le e-1$, so at least two distinct primes must be at most $2(e-1)$. This also applies after replacing each $m_i$ by $`\gcd(m_i,\mathop{\mathrm{lcm}}(1,\ldots,D))`$ and recomputing $e,W$. Every pairwise gcd is unchanged, so the Chinese remainder theorem preserves disjointness. One can also clip each prime exponent at the second largest exponent of that prime across the family. This is the private-factor reduction in [O’Bryant, Lemma 6](https://arxiv.org/pdf/math/0604347#page=3).

The proof first decomposes the set left by the smaller moduli. It then assigns different larger classes to different pieces. In particular, a larger class need not itself be contained in one piece.

The [next reduction](three-primes.md) uses this argument to give an effective cutoff for all families involving at most three primes, uniform in the choice of primes. The resulting finite search is still open.

## Digits and a support bound

Use the uniform probability space of residues modulo the least common multiple of the moduli. By the Chinese remainder theorem this is a product of independent digits. For each prime $q$ there are as many base-$`q`$ digits as the largest exponent of $q$ in a modulus. A class modulo $m$ fixes the first $`v_q(m)`$ digits for each $q$, starting with the least significant.

The weight of a set of digits is the product of their alphabet sizes, with weight 1 for the empty set. A function of a set of digits means a function constant when all those digits are fixed. Call a function a sum of weight at most $X$ if it is a sum of functions, each of a digit set of weight at most $X$.

**Support bound.** Any nonzero such sum is nonzero on a fraction at least $1/X$ of the product. To see this, use induction on the number of digits. A nonzero constant requires $X\ge1$. Otherwise choose a digit with two different slices, meaning restrictions to two values of that digit. If the alphabet size is $q$, their difference is a sum of weight at most $X/q$. Only summands using the digit contribute. By induction the difference is nonzero on a fraction at least $q/X$ of the remaining space. At least one of the two values of the original function is then nonzero, giving the bound.

Let $F$ be the complement of the classes with $m_i\le D$ and $`f=\mathbf 1_F`$. By disjointness its mean is $W/D$. Subtracting these class indicators from 1 expresses $f$ as a sum of weight at most $D$. If $F$ is empty, the theorem follows at once. Otherwise $W\ge1$ by the support bound.

## Fixing the majority values

Set aside the one prime $p\le2W$ if present. All other digits are called large here. If there is no such $p$, the space of the digits set aside is a singleton.

For each large digit of alphabet size $q>2W$, group its labels according to equality of their slices of $f$. There is a group with more than half the labels. In fact, if two slices differ, their difference has support of measure at least $q/D$ by the support bound. Consequently the sum of their means is at least $q/D$. Take a slice of minimum mean $u\le W/D\lt q/(2D)$. If the proportion of equivalent labels were $\alpha\le1/2$, the overall mean would be at least

```math
 \alpha u+(1-\alpha)(q/D-u)\ \ge\ q/(2D),
```

a contradiction. Choose one representative of this majority group as the default label.

Fixing any collection of large digits to their defaults cannot increase the mean. To check this, fix them successively. In each remaining digit the original majority labels still have identical slices. The current function is a sum of weight at most $D$ and has mean at most $W/D$. The preceding argument shows that the minimum slice belongs to a strict majority, which must meet the original majority. Thus the specified default has minimum mean at this step too.

## Why the expansion is disjoint

Write $x$ for the large digits and $z$ for the others. For a set $A$ of large digits, let $d$ be its weight. Choose a label $b_j$ outside the majority group in each digit $j\in A$. For $B\subseteq A$ let $x(B)$ assign these labels on $B$ and the default labels at every other large digit. Define

```math
 h_{A,b}(z)=\sum_{B\subseteq A}(-1)^{\lvert A\rvert-\lvert B\rvert} f(x(B),z).
```

By inclusion-exclusion,

```math
 f(x,z)=\sum_{A,b} h_{A,b}(z)\,\mathbf 1_{\{x_j=b_j\ \text{for every }j\in A\}}.
```

Indeed, replace majority labels by defaults without changing $f$ and apply subset inversion to the remaining labels. The empty assignment is included.

Any summand in the original expression for $f$ that omits a digit of $A$ cancels from the difference. Thus $h_{A,b}=0$ when $d>D$. Otherwise it is constant on each residue class of $z$ modulo the largest available power $t$ of $p$ satisfying $dt\le D$. Use $t=1$ if there is no prime set aside. This is the step that uses just one such prime. All the original summands that survive the difference fix initial segments of the same chain of digits in $z$, each of length at most the length used by $t$.

On one such residue class $Q$ of measure $1/t$, suppose $h_{A,b}$ is neither 0 nor 1. For **each** $z\in Q$ some proper subset $B\subsetneq A$ must have $f(x(B),z)=1$, since the term with $B=A$ alone is 0 or 1. Set all large digits outside $A$ to their defaults and randomize the digits in $A$ uniformly. The probability of realizing that value of $f$ at $z$ is strictly greater than $W/d$. Indeed, every digit of $A\setminus B$ can take any of its more than $q/2>W$ majority labels while those in $B$ take their prescribed labels. At least one digit is in the difference. The choice of $B$ can vary with $z$. Thus the restricted mean is strictly greater than $W/(dt)\ge W/D$, contradicting the preceding section.

All coefficients take values 0 or 1. Since $f$ itself is an indicator, the pieces

```math
 R=\{x_j=b_j\text{ for }j\in A\}\times Q
```

with coefficient 1 are disjoint and exhaust $F$. Each has measure $1/(dt)$ and contributes $w_R=D/(dt)\ge1$ to $W$. In particular their number is at most $W$. The sets $A$ need not have been assumed to be initial segments of digits.

## Assigning the large moduli

Consider one original class $C_i$ with $m_i>D$, contained in $F$. It fixes a prefix of the small digits, say of weight $s_i$ (take 1 in their absence). Give all its free large digits their defaults and vary $z$ uniformly over its small prefix. Each piece $R$ encountered has its prescribed large digits already fixed by $C_i$, because its labels lie outside the majority groups. It accounts for a fraction at most $\min(1,s_i/t)$ of this experiment.

There is an encountered piece with $d s_i>D/(2W)$. Otherwise each piece would account for a fraction at most

```math
 \frac{s_i}{t}\ \le\ \frac{D}{2Wdt}=\frac{w_R}{2W},
```

summing to at most $1/2$ although the pieces cover the experiment. Assign the class to any piece satisfying the strict inequality.

Two classes $C_i,C_j$ assigned to the same piece agree on their common small digits, since both prefixes meet $Q$ and are nested. They agree on the large digits in $A$. Their disjointness forces a conflicting shared digit outside these, of some large prime $q>2W$. Their gcd counts all shared digits with multiplicity by position. It is therefore at least

```math
 qd\min(s_i,s_j)>D.
```

This contradicts the definition of $D$. Thus the assignment is injective and $e\le W$, proving the theorem.

## Limit

With two small primes, a coefficient in the expansion can be a sum of functions of incomparable residue moduli. Its being negative at a point need not force negativity on a whole cell of measure at least $d/D$. The support bound applies to nonzero values of the full sum and does not give the same bound for its negative part.
