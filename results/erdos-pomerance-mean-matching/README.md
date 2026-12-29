# Erdős–Pomerance’s mean matching conjecture

How long must an interval be for every integer from 1 through $`n`$ to get a different multiple in it? For instance, in $`(4,8]`$ the integers 2 and 4 must take 6 and 8, leaving no choice for 3. One more position works by assigning 5, 6, 9 and 8 in that order.

Paul Erdős and Carl Pomerance asked about the **average over starting points** in [their 1980 paper, pp. 158–159](https://math.dartmouth.edu/~carlp/PDF/matching.pdf#page=12). The answers for integers and primes differ by a growing factor.

## All integers

Write $`f(n,m)`$ for the least length $`h`$ that works in $`(m,m+h]`$, and $`L=\mathrm{lcm}(1,\ldots,n)`$. The authors conjectured that the mean is at most $`n`$ times a fixed power of $`\log n`$, up to a constant. The [proof for integer divisors](PROOF.md) gives

```math
n(\log n)^{1-o(1)}
\le \frac1L\sum_{m=1}^{L} f(n,m)
\ll n(\log n)^2\frac{\log\log n}{\log\log\log n}.
```

The upper bound settles the conjecture. Choose each multiple so that the part made up of primes at most $`n`$ recovers the requested divisor exactly. A random sieve controls how long this search takes. For the lower bound, give a high weight to squarefree divisors with many prime factors and bound the largest weight a single position can carry.

## Primes

Request only the primes through $`n`$ and average over a period of length $`\prod_{p\le n}p`$. The [prime proof](PRIMES.md) gives

```math
g_{\mathcal P}(n)=2n-
\left(24^{1/3}\Gamma(4/3)+o(1)\right)(n\log n)^{2/3}.
```

Thus the ratio to $`n`$ tends to 2. Near the threshold, the principal obstruction is a pair of primes with the same sole available multiple. The proof gives the limiting law and controls the tails needed to pass to the expectation.

## Scope and verification

**Lean status:** partial. [`ErdosPomeranceMeanMatching.lean`](../../lean/Conjectures/ErdosPomeranceMeanMatching.lean) proves the upper bound and its tail estimate from a Banks–Ford–Tao sieve consequence and a Mertens product bound, which enter as explicit hypotheses. It uses only the standard axioms. The lower bound and the prime asymptotic are not formalized. See the [formalization scope](FORMALIZATION.md).

These are written proofs with [finite cross-checks](check.py) and a [source and proof audit](REVIEW.md). No independent mathematical review or peer review is claimed. Neither result determines the exact growth of the all-integer mean or the worst-case lengths in [Erdős 711(i)](https://www.erdosproblems.com/711) and [Erdős 860](https://www.erdosproblems.com/860). The diagonal problem [Erdős 710](https://www.erdosproblems.com/710) fixes the starting point. [Yi Yu’s diagonal result](https://zenodo.org/records/24733551/files/ext_erdosproblems_710_erdos_710_sc_ext1.pdf#page=1) gives an exact formula for the fewest omissions needed to match the denominators in $`(\alpha n,n]`$ into $`(n,Y]`$ for $`81/200\le\alpha<1`$ and integers $`Y\ge n`$. It refines an [earlier restricted range](https://zenodo.org/records/24703633/files/ext_erdosproblems_710_erdos_710_sc.pdf#page=1). Our proofs average over the starting point.

The arguments were developed by OpenAI Codex in Cinna Davis’s [research project](https://github.com/1337isnot1337/solved-conjectures/issues/1380). Credit Erdős and Pomerance for the questions, Banks, Ford and Tao for the random sieve estimate, and the authors cited in the proofs for their results. If you use this work, please credit its authors and cite [Cinna Davis’s site](https://itsdavis.com/) and the [specific proof record](https://github.com/1337isnot1337/solved-conjectures/issues/1380). When author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
