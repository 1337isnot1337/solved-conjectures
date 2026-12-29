# A multiplier bound independent of the size of the number

**Earlier bounds, checked 29 December.** [Yi Yu, Theorem 1](https://zenodo.org/records/24730006/files/ext_erdosproblems_1053_erdos_1053_sc_ext2.pdf#page=1) gives both uniform estimates for $`H_B=\sum_{p^{B+1}\mid n}1/p`$. With $`r_B`$ the largest prime at most $`B+1`$, they are $`k\ll(1+H_1)e^{H_1}`$ at $`B=1`$ and $`k\ll_B\exp((r_B-1)H_B)`$ at $`B\ge2`$. The first statement already implies bounded multipliers for bounded $`H_1`$, and the second gives this for each fixed $`B\ge2`$. [Yu’s other Theorem 1](https://zenodo.org/records/24729999/files/ext_erdosproblems_1053_erdos_1053_sc_ext1.pdf#page=1) gives the corresponding estimates with a different exceptional set.

The original comparison used [Yu’s morning paper](https://doi.org/10.5281/zenodo.24714397). DataCite registered the [exceptional-set estimate](https://api.datacite.org/dois/10.5281/zenodo.24729999) at 20:21:06 UTC and the [fixed-threshold estimate](https://api.datacite.org/dois/10.5281/zenodo.24730006) at 20:21:24 on 1 December. The commits for [the first local bound](https://github.com/1337isnot1337/solved-conjectures/commit/f9258324d013a06912e2d49d3e9b7b5abb384b66) and [the sharper version](https://github.com/1337isnot1337/solved-conjectures/commit/afc85a7e5b0c0e33fed50b5dee4fdbbe97d7167e) are timestamped 20:44 and 21:26 UTC. We credit Yu for the two uniform estimates. The [weighted calculation](weighted-exceptions.md#allowing-different-costs-in-different-progressions) also assigns a separate cost to each exceptional prime. No priority claim is made for that refinement.

Let $`\sigma(n)=kn`$ with $`k`$ a positive integer. For a fixed integer $`B\ge1`$, put $`H_B(n)=\sum_{p^{B+1}\mid n}1/p`$, summing over primes.

**Theorem.** There is a constant $`C_B`$, independent of $`n`$, such that

```math
k\le C_B\exp((B+1)H_B(n)).
```

In particular, bounded $`H_B`$ for one fixed $`B`$ implies bounded multipliers. Conversely, on every sequence of unbounded multipliers tending to infinity, $`H_B(n)\ge(\log k)/(B+1)-O_B(1)`$ for each fixed $`B`$. This argument strengthens the morning estimate of [Yi Yu](https://doi.org/10.5281/zenodo.24714397), which has an additional factor $`\log\log\log n`$. It uses Yu's forbidden residues and his sieve estimate.

### Varying the sieve limit with the counting interval

Write $`a_p=v_p(n)`$, $`E=\{q:a_q>B\}`$ and $`H=H_B(n)`$. Let $`t`$ be large. For each $`1\le j\le B`$, fix a prime $`r\mid j+1`$. To count primes of exponent $`j`$ in $`(t,2t]`$, use $`z=t^{1/K}`$ with $`K`$ a sufficiently large constant depending only on $`B`$. Sieve out the zero class at every prime up to $`z`$ and also the $`r-1`$ classes of order $`r`$ at primes $`q\equiv1\pmod r`$ outside $`E`$, with $`2r\lt q\le z`$. The normalization product $`W`$ in the [upper sieve](reciprocal-sieve.md#uniform-upper-sieve) satisfies

```math
\log W\ge\log\log z+(r-1)\sum_{\substack{2r\lt q\le z\\q\equiv1\pmod r}}\frac1q
 -(r-1)H-O_B(1)\ge 2\log\log z-BH-O_B(1).
```

The second bound is Mertens' theorem in a fixed progression. Thus the number surviving is $`\ll_B e^{BH}t/(\log t)^2+O_B(\sqrt t)`$. A prime of exponent $`j`$ that hits one of the classes of order $`r`$ contributes a prime $`q`$ to $`\sigma(n)`$. Across all $`j`$, at most $`Bz+\log k/\log 2`$ distinct primes can do this since $`v_q(\sigma(n))=a_q+v_q(k)`$. Summing the bound over the finitely many $`j`$ and taking $`K\ge2`$ gives

```math
\#\{t\lt p\le2t:1\le a_p\le B\}
\ll_B e^{BH}\frac{t}{(\log t)^2}+\sqrt t+\log(2k).
```

Choose $`T=\max(C'_B,(1+\log(2k))^2,\exp(e^{BH}))`$. Divide the count by $`t`$ and sum on dyadic intervals $`t=2^iT`$ to infinity. The first terms sum to $`O_B(e^{BH}/\log T)=O_B(1)`$. The square-root and multiplier terms each have bounded sum. Hence primes of exponent at most $`B`$ above $`T`$ contribute $`O_B(1)`$ to the reciprocal sum. Below $`T`$, Mertens' theorem bounds the sum over all primes by $`\log\log T+O(1)`$. The Euler product now gives

```math
\log k\le H+\max\{BH,\log\log(2+\log(2k))\}+O_B(1).
```

Here the additive constant absorbs the fixed lower limit and the absolute constants in $`\log\log T`$. If the maximum is $`BH`$ the theorem follows. In the other case, $`\log\log(2+\log(2k))\le [B/(B+1)]\log k+O_B(1)`$ gives $`\log k\le(B+1)H+O_B(1)`$ as well.

### Scope and source check

In the morning paper Yu uses a common sieve limit for all large primes and obtains $`k\ll_B e^{(B+1)H_B(n)}\log\log\log n`$. Here the limit grows in each dyadic interval. The resulting reciprocal sums converge above a cutoff that depends only on $`H_B(n)`$ and $`k`$; the last inequality absorbs that dependence on $`k`$. [Yu's manuscript](https://doi.org/10.5281/zenodo.24714397)

Earlier work by Yamada gives bounds on the smallest prime factor for multiperfect numbers subject to exponent restrictions. His theorem has parameters for the multiplier and exceptional factors. The multiplier bound here leaves the reciprocal sum of the high-exponent primes unrestricted on the right side. For #1053 the missing case is a sequence on which that sum grows rapidly for every fixed $`B`$. [Yamada](https://arxiv.org/abs/1609.08795) · [Full problem](https://www.erdosproblems.com/1053)
