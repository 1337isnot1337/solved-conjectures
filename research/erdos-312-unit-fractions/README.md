# Erdős–Graham problem 312

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1343) · [Problem statement](https://www.erdosproblems.com/312) · [Source and priority screen](prior-art.md)

Does some absolute $`c>0`$ work for every $`K>1`$ and every sufficiently large finite multiset of positive integers of reciprocal sum greater than $`K`$, so that a submultiset has reciprocal sum in $`(1-e^{-cK},1]`$?

**Partial theorem, written proof awaiting independent review.** [The frequency count](frequency-count.md) reduces the question to prime denominators alone. More precisely, let $`x`$ be large. After removing a closest subsum below 1 and combining equal fractions as in [Korsky, Section 2](https://arxiv.org/pdf/2607.04157v2), a gap of at least $`e^{-x}`$ forces

```math
 \sum_{n\ {\rm composite}}\frac{m_n}{n}
 +\sum_{p\ {\rm prime}}\min\left(\frac{m_p}{p},\frac{\log p}{x}\right)
 \ll x .
```

Here $`m_n`$ is the remaining multiplicity. Only primes with $`m_p/p>(\log p)/x`$ can contribute an unbounded multiple of $`x`$. For those primes the product bound $`\sum \log p\ll x^2`$ follows, but the necessary estimate $`\sum m_p/p\ll x`$ is missing.

The proof is analytic. It uses the window containing the multiples of the denominators, then counts possible cofactors of the largest prime. It includes all Fourier estimates, with attribution to Korsky. There is no Lean verification or claim of a complete solution.
