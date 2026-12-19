# Erdős–Graham problem 312

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1343) · [Problem statement](https://www.erdosproblems.com/312) · [Source and priority screen](prior-art.md)

Does some absolute $`c>0`$ work for every $`K>1`$ and every sufficiently large finite multiset of positive integers of reciprocal sum greater than $`K`$, so that a submultiset has reciprocal sum in $`(1-e^{-cK},1]`$?

**Large-prime case, 12 December.** The [cube-root threshold](cube-threshold.md) obtains the conjectured exponential rate when at most $K/2$ distinct primes below $`\exp(K^{1/3}(\log K)^8)`$ divide the denominators. It uses a [simultaneous residue estimate via algebraic curves](curve-sieve.md) to lower the earlier [square-root cutoff](heavy-primes.md). The unrestricted small-prime case remains open. Author checks only.

**Improved general bound.** A separate Codex session [reviewed the two arguments](https://github.com/1337isnot1337/solved-conjectures/issues/1343#issuecomment-7632777946). [Publication PR 1398](https://github.com/1337isnot1337/solved-conjectures/pull/1398) includes finite checks and the scope of the result. The [prime-frequency packing proof](prime-spectrum.md) gives

```math
 \Delta(A)\le\exp(-c\sqrt K\log K)
```

for every multiset of reciprocal sum above $`K`$ and all sufficiently large $`K`$. This improves the exponent in [Korsky v2](https://arxiv.org/abs/2607.04157v2) by a factor of order $`\sqrt{\log K}`$. It falls short of the conjectured linear exponent. The proof samples prime coordinates where the residues of the exceptional frequencies are small. An integral determinant bounds their dimension, which permits a volume estimate. Randomizing over several coefficient scales then controls their combined contribution.

**Reduction to prime denominators.** [The frequency count](frequency-count.md) reduces the question to prime denominators alone. More precisely, let $`x`$ be large. After removing a closest subsum below 1 and combining equal fractions as in [Korsky, Section 2](https://arxiv.org/pdf/2607.04157v2), a gap of at least $`e^{-x}`$ forces

```math
 \sum_{n\ \mathrm{composite}}\frac{m_n}{n}
 +\sum_{p\ \mathrm{prime}}\min\left(\frac{m_p}{p},\frac{\log p}{x}\right)
 \ll x .
```

Here $`m_n`$ is the remaining multiplicity. Only primes with $`m_p/p>(\log p)/x`$ can contribute an unbounded multiple of $`x`$. For those primes the product bound $`\sum \log p\ll x^2`$ follows, but the necessary estimate $`\sum m_p/p\ll x`$ is missing.

The proof is analytic. It uses the window containing the multiples of the denominators, then counts possible cofactors of the largest prime. It includes all Fourier estimates, with attribution to Korsky. There is no Lean verification or claim of a complete solution.
