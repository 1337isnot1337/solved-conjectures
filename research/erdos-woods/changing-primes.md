# How large a prime must change exponent?

**Partial theorem.** Fix a positive offset $`h`$ and a finite set of primes $`S`$. There are only finitely many distinct positive starts $`x<y`$ for which both $`y/x`$ and $`(y+h)/(x+h)`$ have all their numerator and denominator primes in $`S`$. There is an effective bound on $`y`$ depending only on $`S,h`$. Primes with the same valuation in an aligned pair can be arbitrarily large without entering the hypothesis.

Consequently in a hypothetical length-three Erdős–Woods match, **at least two positions** have a prime changing exponent of size at least

```math
\left(\frac12-o(1)\right)
 \frac{\log_2 y\,\log_3 y}{\log_4 y},
```

as the larger starting integer $`y`$ tends to infinity. Here $`\log_j`$ denotes the $`j`$-fold iterated natural logarithm. The same conclusion holds at all but at most one position in a matching block of *any* length at least three, uniformly as $`y`$ increases. The changing primes need not be distinct in this assertion.

## Two linear forms in logarithms

Write $`q_0=y/x=A_0/B_0`$ and $`q_h=(y+h)/(x+h)=A_h/B_h`$ in lowest terms. Put $`g_0=\gcd(x,y)`$ and $`g_h=\gcd(x+h,y+h)`$. Then $`y=g_0A_0`$ and $`y+h=g_h A_h`$. Set $`Y=3(y+h)`$, $`L=1+\log\log Y`$, and let

```math
K=10^7\,30^{r+1}(r+2)^5
          \prod_{p\in S}\max(1,\log p),\qquad r=|S|.
```

We use Matveev's real logarithmic-form estimate over the rationals. If a product different from one consists of powers of primes in $`S`$, its distance from one is at least $`\exp(-KL)`$ for the exponents used below. If one additional positive rational of height at most $`\log(x+h)`$ occurs to exponent one, the lower bound is $`\exp(-KL\log(2(x+h)))`$. Indeed the integer exponents have absolute value at most $`2\log Y/\log 2`$, since each comes from a ratio of products of at most two integers bounded by $`y+h`$. The logarithmic heights of the prime bases are $`\log p`$. The rational case of the cited estimate has leading constant $`1.4\cdot30^{t+3}t^{4.5}`$ for $`t`$ bases, and the displayed $`K`$ also absorbs the factor needed to bound $`1+\log(2\log Y/\log 2)`$ by a constant times $`L`$. Bases equal to one and zero exponents are omitted. [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/2006/163-3/p05)

The first product $`q_0/q_h`$ is an $`S`$-unit and

```math
0<\frac{q_0}{q_h}-1
=\frac{h(y-x)}{x(y+h)}<\frac h x .
```

This bounds $`\log(2(x+h))`$ by $`\log(4h)+KL`$. For the second product use the extra rational $`g_h/g_0`$, of logarithmic height at most $`\log(x+h)`$. The other factor $`A_h/A_0`$ is an $`S`$-unit. Their product is $`(y+h)/y`$, so its distance from one is exactly $`h/y`$. We obtain the effective inequality

```math
\log(y/h)\le KL\big(\log(4h)+KL\big).
```

For fixed $`h,S`$ its right hand side grows only as $`(\log\log y)^2`$, which gives a computable upper bound. More generally, for every fixed $`C`$ and $`h\le C\log Y`$ it gives, uniformly,

```math
\log_2 Y \le 2\log K+2\log L+O_C(1).
```

Indeed $`Y\le 6h\max(1,y/h)`$ and $`\log(4h)\ll_C L`$ in this range.

## Passing from two positions to a block

Let $`P`$ be the largest prime where either of the two ratios has nonzero valuation. Use all primes through $`P`$ for $`S`$. The prime number theorem gives

```math
\log K\le(1+o(1))\frac{P\log\log P}{\log P}.
```

As $`Y`$ grows with $`h\le C\log Y`$, the preceding bound forces $`P`$ to tend to infinity. Inverting the increasing asymptotic function $`P\log\log P/\log P`$ gives the stated lower bound with $`Y`$ in place of $`y`$.

Now take a matching block of length $`k`$. Every prime at most $`k`$ divides its separation, so Chebyshev's bound gives $`\log y\gg k`$ uniformly. Choose **any** two different positions. Their separation $`h`$ is at most $`k`$, and their larger input lies between $`y`$ and $`y+k`$. The estimate just proved applies uniformly, with the iterated logarithms asymptotic to those at $`y`$. Applying it to the two positions with the smallest largest changing primes proves the assertion. In a radical match every changing prime divides both aligned terms and their difference. Large shared primes of equal exponent do not satisfy this conclusion.

## Product of the changing primes above the block length

Let $`R`$ be the product of the distinct primes $`p>k`$ that change exponent somewhere in the block. Uniformly as $`k`$ tends to infinity,

```math
\log R\ge
 \left(\frac14-o(1)\right)
 k\log_2 y\,\frac{\log k}{\log_2 k}.
```

To see this, use the disjoint adjacent pairs of positions $`(0,1),(2,3),\ldots`$. Discard pairs with any changing prime at most $`k`$. The [prime-power divisibility bound](prime-power-divisibility.md) implies that any such $`p`$ changes exponent at no more than four positions, because a change requires a multiple of $`p^{v_p(y-x)+1}>k/2`$ in one of the two rows. Thus $`k/2-O(\pi(k)+1)`$ disjoint pairs remain.

For each remaining pair use its *actual* changing primes for $`S`$. With all $`p>k`$, the terms $`O(r+\log(r+2)+1)`$ in $`\log K`$ are $`o(\sum_{p\in S}\log\log p)`$ uniformly. Also $`\log L=o(\log_2 y)`$ uniformly, since $`\log y\gg k`$. It follows that each pair contributes at least $`(1/2-o(1))\log_2 y`$ to the sum of $`\log\log p`$. Each such prime is confined to one position, so no prime is counted in two pairs. Finally $`\log p/\log\log p\ge\log k/\log\log k`$ for $`p>k`$ sufficiently large. This proves the product bound.

This concerns the primes with unequal valuations only. Balasubramanian, Shorey and Waldschmidt already gave lower bounds on the separation and used the radical of the entire block in their argument. The restricted product above still divides the separation. Its lower bound allows the separation and the set of changing primes to increase together, as the full conjecture permits in a hypothetical family. [1989 paper, Sections 3–4](https://doi.org/10.1007/BF01952052)
