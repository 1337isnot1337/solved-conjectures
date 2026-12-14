# Three logarithmic densities of a homogeneous system

A **homogeneous system** $\sigma$ is a nonempty collection of nonempty finite sets of positive integers, closed under multiplication of every member by any positive integer. Say $A$ is free if it contains no member of $\sigma$. In particular every subset of a free set is free. Dividing all elements by a common divisor preserves freeness, since a forbidden set in the quotient could be multiplied back.

Put

```math
 H_A(x)=\sum_{\substack{n\le x\\ n\in A}}\frac1n,
 \qquad L(x)=\max_{A\ \mathrm{free}} H_A(x).
```

There are three ways to optimize the logarithmic density,

```math
 a=\sup_{A\ \mathrm{free}}\liminf_{x\to\infty}\frac{H_A(x)}{\log x},
 \qquad
 b=\sup_{A\ \mathrm{free}}\limsup_{x\to\infty}\frac{H_A(x)}{\log x},
 \qquad
 c=\lim_{x\to\infty}\frac{L(x)}{\log x}.
```

For $a$ and $b$ one set must work across the cutoffs. For $c$ each cutoff allows a new set. In [Klotz's 1977 paper, pp. 19–22](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3213.pdf#page=3), the first two numbers are the lower and upper logarithmic densities of the system. The last uses the normalization in his formula (11). Klotz gives conditions under which the three coincide.

**Theorem.** The limit defining $c$ exists for every homogeneous system. The exact range of the triple is

```math
 \boxed{0\le a\le b\le c\lt 1.}
```

Every triple in this range is attained even if each forbidden set must be a pair $`\{x,rx\}`$ with integer $`r\ge2`$. The systems constructed below have individual free sets attaining each of the two suprema.

Thus the finite optimum always has a limiting coefficient. Either equality with the other densities can fail, and the two gaps can be prescribed simultaneously. The systems here may impose infinitely many different ratios and conditions on the smaller member. The question on p. 23 of Klotz about a **single linear equation** is separate. See the [source notes](prior-art.md).

## 1. The finite maximum always converges after normalization

For $`y\ge1`$ let $S_y$ be the positive integers with all prime factors at most $y$, and $R_y$ those with all prime factors greater than $y$. Each includes 1. Set

```math
 d_y=\prod_{p\le y}(1-1/p),\qquad
 w_y=\sup_{A\subseteq S_y,\ A\ \mathrm{free}}\sum_{n\in A}\frac1n,
 \qquad c_y=d_y w_y .
```

The total weight on $S_y$ is $`1/d_y`$ by geometric summation. Approximations by finite free sets are therefore enough in $w_y$.

For $`1\le y\le z`$, split $S_z$ into the disjoint parts $m S_y$ with $`m\in S_z\cap R_y`$. On each part a free set contributes weight at most $`w_y/m`$. As $`\sum_{m\in S_z\cap R_y}1/m=d_y/d_z`$, we have $`c_z\le c_y`$. Write $`C=\lim_y c_y`$. Any single forbidden pattern is contained in some $S_y$. At least one of its finitely many weights must be lost, giving $`C\lt1`$.

For fixed $y$ define

```math
 W_y(x)=w_y\sum_{\substack{m\in R_y\\m\le x}}\frac1m .
```

The same separation into parts gives $`L(x)\le W_y(x)`$. Since $R_y$ is periodic of density $d_y$, $`W_y(x)=c_y\log x+O_y(1)`$. In particular $`\limsup L(x)/\log x\le C`$.

For the reverse estimate choose $`z=x\ge y`$. Every integer at most $x$ is in $S_x$. Split a free subset of $S_x$ as above. For each $m$ the missing weight relative to $`w_y/m`$ is nonnegative. Sum these losses, keeping just the parts with $`m\le x`$. In those parts the total weight selected up to $x$ is at most $L(x)$. Any excess from larger integers is at most

```math
 E_y(x)=\sum_{\substack{m\le x\\m\in R_y}}\frac1m
       \sum_{\substack{n\in S_y\\n\gt x/m}}\frac1n .
```

Taking the supremum of the selected weight on $S_x$ gives

```math
 0\le W_y(x)-L(x)\le\frac{c_y-c_x}{d_x}+E_y(x).
 \tag{1}
```

For fixed $y$ the last term is bounded. Interchanging the sums gives an inner harmonic sum over $`x/n\lt m\le x`$ of at most $`1+\log n`$. The series $`\sum_{n\in S_y}(1+\log n)/n`$ converges by the finite product of geometric series and their first moments.

We use $`d_x^{-1}\ll\log x`$ for $`x\ge2`$. Indeed the factorization of $`\lfloor x\rfloor!`$ gives $`\sum_{p\le x}(\log p)/p\le2\log x`$, since $`\lfloor x/p\rfloor\ge x/(2p)`$. Changing the exponent from 1 to $`s=1+1/\log x`$ in the reciprocal product changes its logarithm by at most $`\sum_{p\le x}(1-p^{1-s})/(p-1)\le4`$. The new product is at most $`\sum_{n\ge1}n^{-s}\le1+\log x`$.

Divide (1) by $`\log x`$ and let $x$ grow for fixed $y$. With an absolute constant $K$ this gives

```math
 \liminf_{x\to\infty} L(x)/\log x\ \ge\ c_y-K(c_y-C).
```

Letting $y$ grow proves $`c=C=\inf_y c_y`$. The remaining necessary inequalities follow from the definitions.

### A consequence for multiples

For any set $D$ let $`\mathcal M(D)=\bigcup_{d\in D}d\mathbb N`$. The logarithmic densities of the multiples of the first finitely many elements of $D$ converge to that of $`\mathcal M(D)`$. This is the Davenport–Erdős property we need.

Indeed, forbid all singletons from $`\mathcal M(D)`$. The optimum is the whole complement, so the logarithmic density of the complement exists. For each fixed $y$, retaining only the divisors in $`D\cap[1,T]`$ gives a larger complement. Its density is bounded above by the corresponding $c_y$. As $`T\to\infty`$ that bound tends to $c_y$ for the full system by dominated convergence on $S_y$. Now take the infimum over $y$. Empty families in this argument simply give the whole complement of density one.

## 2. Many forbidden ratios at small finite cost

We need a set $R$ of integers greater than one with natural density one, for which forbidding all pairs $`\{n,nr\}`$ with $`r\in R`$ leaves $`c\ge1-\varepsilon`$ for a prescribed $`\varepsilon\gt0`$. We adapt the prime-factor profile method of [Ahlswede, Khachatrian and Sárközy, Theorem 4(ii)](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/146.pdf) to the weighted optimization in Section 1.

Choose disjoint finite sets of primes $P_j$, $`j\ge1`$, so that

```math
 \mu_j=\sum_{p\in P_j}\frac1{p-1}
 \quad\text{satisfies}\quad
 \sum_{j\ge1}\frac{128}{\mu_j}\lt\varepsilon .
```

This is possible by divergence of the sum of the reciprocals of the primes. Define $`\Omega_j(n)=\sum_{p\in P_j}v_p(n)`$ and take

```math
 R=\{r:\Omega_j(r)\ge\mu_j/2\text{ for some }j\}.
```

In natural density the valuations at any fixed finite set of primes are independent, with $`\Pr(v_p=k)=(1-1/p)p^{-k}`$ by the Chinese remainder theorem. Truncating at $K$ has exceptional upper density at most $`\sum_{p\in P_j}p^{-K}`$. The mean and variance of $v_p$ are $`1/(p-1)`$ and $`p/(p-1)^2`$. Hence $`\Omega_j`$ has mean $`\mu_j`$ and variance at most $`2\mu_j`$. Chebyshev's inequality gives upper density at most $`8/\mu_j`$ for the complement of $R$, for every $j$. It is therefore zero.

On $S_y$ use probability mass $`d_y/n`$ at $n$. Here the same independent geometric laws hold at primes up to $y$, with other valuations zero. Let $`\mu_{j,y}`$ be the resulting mean of $`\Omega_j`$. With probability at least $`1-\varepsilon`$ we have simultaneously

```math
 |\Omega_j(n)-\mu_{j,y}|\lt\mu_j/8
 \qquad (j\ge1)
```

by the variance bound and a union bound. Two such numbers $n,nr$ have $`\Omega_j(r)\lt\mu_j/4`$ for all $j$, so they cannot form a forbidden pair. This gives $`c_y\ge1-\varepsilon`$ for every $y$, proving the assertion by Section 1.

### The opposite extreme

A set is primitive if no two distinct members are comparable by divisibility. For the family of primitive sets Behrend’s bound gives $`L(x)=o(\log x)`$. For completeness this also follows from the same probability model.

For each $`p\le y`$ first sample $`\lfloor v_p/2\rfloor`$. Independently of it, the parity bit is 1 with probability $`1/(p+1)`$. Generate that bit by making its position active with probability $`2/(p+1)`$, then using a fair bit when active and zero otherwise. Do this independently over primes. Conditional on the integer parts and the active positions, the primitive set is an antichain of a uniform Boolean cube of dimension $m$, the number of active positions. Its probability is at most $`2^{-m}\binom m{\lfloor m/2\rfloor}`$ by Sperner's theorem. This tends to zero as $m$ grows. Since the mean of $m$ diverges and its variance is at most its mean, $m$ tends to infinity in probability. The bound in expectation tends to zero uniformly in the primitive set, and Section 1 applies.

## 3. Intermittent restrictions and densities of single sets

Choose integers $`T_1\ge 2`$, $`T_{i+1}=T_i^{i+2}`$. In particular $`\log T_i=o(\log T_{i+1})`$. Keep only some of the ratios from Section 2,

```math
 U=R\cap\bigcup_{j\ge1}[T_{2j-1},T_{2j}].
```

Three observations will allow us to separate the three densities.

**Permanent restriction.** If a set $A$ avoids ratios in $R$, it has logarithmic density zero. Indeed for each fixed $`m\in A`$, the elements of $A$ divisible by $m$ lie in $`m(\mathbb N\setminus R)`$, of natural and therefore logarithmic density zero. For a finite initial part $D$ of $A$ this holds on $`\mathcal M(D)`$ as well. By Section 1 the logarithmic density of $`\mathcal M(A)\setminus\mathcal M(D)`$ tends to zero as $D$ increases to $A$. These two bounds cover $A$.

**Intermittent restriction.** If $A$ avoids ratios in $U$, then $`H_A(T_{2j})/\log T_{2j}\to0`$. For fixed $`m\in A`$ the same argument up to $T_{2j}$ admits additional multiples $mr$ only for $`r\lt T_{2j-1}`$. Their weight is at most $`(1+\log T_{2j-1})/m=o(\log T_{2j})`$. Apply this for finitely many $m$ first, then use the same bound for the remaining multiples.

**Intervals without restrictions on ratios.** Let $E$ be a fixed set of allowed integers. Suppose that on $E$ only some pairs with ratios in $U$ are forbidden. Let $L_E(x)$ be the finite maximum there and suppose $`L_E(x)/\log x\to l`$. Then there is a single free subset of $E$ with upper logarithmic density $l$. For every $j$ take a maximizing set up to $`X_j=T_{2j+1}-1`$, retaining only its terms above $`T_{2j}^2`$. The weight discarded is $`o(\log X_j)`$. Between a new term and any earlier retained term the ratio is strictly between $T_{2j}$ and $T_{2j+1}$, since earlier terms are below $T_{2j}$. Thus the union remains free. Along $X_j$ it attains the required upper density, and the finite bound excludes a larger one.

## 4. Prescribing three numbers simultaneously

Let $p_1,p_2,\ldots$ be the primes in increasing order. Define

```math
 s(n)=\sum_{i\ge1}2^{-i}\mathbf{1}_{p_i\mid n},
 \qquad E_t=\{n:s(n)\le t\}\qquad (0\le t\le1).
```

The function $s$ is nondecreasing under divisibility. The natural densities $`F(t)=d(E_t)`$ exist and give a continuous function with $`F(0)=0`$ and $`F(1)=1`$. Indeed the first $k$ binary digits have the independent laws with probabilities $1/p_i$ of a one. The largest probability of a specified prefix is $`\prod_{i\le k}(1-1/p_i)\to0`$. Truncating to $k$ digits can only make membership ambiguous in the interval of width $`2^{-k}`$ containing the threshold, up to an adjacent endpoint. This proves existence and continuity. These are also the logarithmic densities by partial summation.

Fix desired numbers $`0\le a\le b\le c\lt1`$. Take $`0\lt\varepsilon\lt1-c`$ in Section 2 and choose $u$ with $`F(u)=a`$. For $`u\le v\le w\le1`$ forbid the pairs $`\{n,nr\}`$, $`r\ge2`$ an integer, when at least one of the following conditions holds.

* $`s(n)\gt u`$ and $`r\in U`$,
* $`s(n)\gt v`$ and $`r\in R`$,
* $`s(n)\gt w`$.

These rules are homogeneous by monotonicity of $s$. Write $`C(v,w)`$ for the limiting finite maximum coefficient. Section 1 also applies to the empty system with coefficient one. For every free set its members outside $E_w$ form a primitive set. By Section 2 they can therefore be discarded at cost $`o(\log x)`$, uniformly even for the optimizing sets. In particular $`C(v,w)`$ is the same coefficient as for the maximum restricted to $E_w$.

Changing either threshold alone changes $`C(v,w)`$ by at most the absolute difference of the two corresponding values of $F$. Indeed from any feasible set one can delete the possible smaller endpoints for which $s(n)$ lies in the interval open at the lower threshold and closed at the higher threshold. This gives a feasible set for the other threshold. In particular $`C(v,w)`$ is continuous on the closed triangle, by changing one coordinate at a time within it.

At $`v=w=u`$ the coefficient is $a$, since $E_u$ itself is free and the rest is primitive. At $`v=w=1`$ the coefficient is at least $`1-\varepsilon`$ by Section 2, since avoiding all ratios in $R$ suffices. We can therefore choose $v$ with $`C(v,v)=b`$. Holding this $v$ fixed, $`C(v,1)\ge1-\varepsilon`$ for the same reason. Choose $w$ with $`C(v,w)=c`$.

For this final system the finite coefficient is $c$. Since $`c\lt1`$, at least one pair is forbidden. Every free set outside $E_u$ avoids $U$ and hence has vanishing normalized weight along the even cutoffs. The part inside $E_u$ has upper logarithmic density at most $a$. The free set $E_u$ itself has density $a$, proving the first assertion about single sets.

Finally the part outside $E_v$ avoids $R$ and has logarithmic density zero. On $E_v$ the finite coefficient is precisely $`C(v,v)=b`$, because the other rules there are unchanged and the part outside $E_v$ for thresholds $`(v,v)`$ is primitive. On $E_v$ only pairs with ratios in $U$ can be forbidden. The third observation in Section 3 now supplies a single free set of upper logarithmic density $b$, which is also the upper bound for every free set. This completes the realization.
