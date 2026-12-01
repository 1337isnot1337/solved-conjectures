# Independent prime-exponent changes in a long match

Suppose a length-$`k`$ match starts at positive integers $`x<y`$. Put $`d=y-x`$ and $`q_i=(y+i)/(x+i)`$ for $`0\le i<k`$. Each prime exponent of $`q_i`$ is an integer, possibly negative.

**Partial theorem.** At least $`(c-1/3-o(1))k`$ different offsets each have an odd exponent at a prime greater than $`k`$, where the error tends to zero uniformly in $`x,y`$ as $`k\to\infty`$ and

```math
c=\prod_p\left(1-\frac{2}{p(p+1)}\right).
```

Such a prime divides no term at any other offset in either block. Consequently the indicated ratios are independent modulo rational squares, and they are multiplicatively independent. In particular, arbitrarily long matches would require unbounded multiplicative rank even if the primes generating the group changed from block to block. For example $`c\ge5/12`$, so the theorem gives at least $`(1/12-o(1))k`$ independent ratios.

## Excluding small primes at many offsets

Consider a prime $`p\mid d`$ with $`e=v_p(d)\ge1`$. As an integer $`n`$ ranges over residues modulo increasing powers of $`p`$, the density of those with $`v_p(n+d)-v_p(n)`$ odd is

```math
\delta_p(d)=\frac{2}{p^e(p+1)}.
```

If the valuations differ, their minimum is exactly $`e`$. Either $`v_p(n)=e+j`$ or $`v_p(n+d)=e+j`$ for $`j\ge1`$, and the two possibilities are disjoint. For odd $`j`$ their total density is $`2(1-1/p)\sum_{j\ge1,\ j\text{ odd}}p^{-e-j}`$. Primes outside $`d`$ never occur in a ratio on the matching block, since every prime dividing either term of a matching pair divides both.

We claim at least $`(c-o(1))k`$ offsets have even exponent at *every* prime $`p\le k`$. Here are the details needed for uniformity in the starts and in $`d`$. First fix a prime cutoff $`z`$ and an exponent $`L\ge2`$. At each $`p\le z`$ dividing $`d`$, discard the two residue classes $`n=0,-d\pmod{p^L}`$ as well as the remaining classes where the parity changes. The surviving fraction modulo $`p^L`$ is at least $`1-2/(p(p+1))-2/p^L`$. For $`p\nmid d`$ impose no restriction. By the Chinese remainder theorem these fractions multiply. In a block of length $`k`$ the difference between the resulting proportion and its periodic mean is at most $`\prod_{p\le z}p^L/k`$, independently of the starts. Take $`L`$ large enough that each lower bound is positive.

For $`z<p\le k`$ dividing $`d`$, an odd change requires $`p^2\mid n`$ or $`p^2\mid n+d`$. Their union over these primes removes at most

```math
2k\sum_{p>z}p^{-2}+2\pi(k)
```

offsets. Since $`\pi(k)=o(k)`$, we can take the lower limit in $`k`$, then let $`L`$ tend to infinity, then $`z`$ tend to infinity. The square-summable tail goes to zero. This proves the claim.

For a simple lower bound on the product, the factors at two and three give $`5/9`$. For primes at least five,

```math
\sum_{p\ge5}\frac{2}{p(p+1)}
\le \sum_{j\ge2}\frac{2}{(2j)(2j+2)}=\frac14 .
```

The remaining product is at least $`3/4`$, giving the stated $`5/12`$.

## Extracting independent ratios

At most $`\lceil k/3\rceil`$ ratios in the full block can be squares by the [three-offset Pell argument](pell-squareclasses.md). Each remaining ratio among the offsets just counted therefore has an odd exponent at some prime $`p>k`$. The prime divides $`x+i`$ and $`y+i`$, and a length-$`k`$ interval contains at most one multiple of $`p`$. Thus its exponent is zero at all other offsets. The selected prime coordinates form an identity matrix in the valuation vectors modulo two. This proves independence modulo squares. An integral multiplicative relation would have all its exponents even, and removing their common power of two rules out a nontrivial relation.

The bound gives a necessary condition for long matches. No independent upper bound on the rank of these rational ratios is supplied by the matching hypothesis here.
