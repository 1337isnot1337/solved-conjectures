# Erdős–Harzheim distinct consecutive sums

[Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349) · [Problem 357](https://www.erdosproblems.com/357) · [Sources, prior work and entry check](sources.md)

Let $`f(N)`$ be the largest length of a strictly increasing list of positive integers at most $`N`$ for which the sums over all nonempty consecutive blocks are distinct. Erdős and Harzheim asked how fast $`f(N)`$ grows and whether $`f(N)=o(N)`$.

## Partial theorem, 11 December 2026

The [infinite construction](infinite.md) gives, for each fixed $`\epsilon>0`$, a single sequence with all these sums distinct and

```math
a_n\sim 3 n^2(\log_2 n)^{2+\epsilon}.
```

The associated Sidon marks have strictly increasing successive gaps and grow as $`n^3(\log_2 n)^{2+\epsilon}`$. The construction permits prescribing any valid finite prefix. A random odd 2-adic multiplier is chosen once for all the marks. A collision would force the earliest mark to have a small positive residual at the band of the next endpoint. The proof bounds how many candidate marks can have such a residual at any later band.

This answers the existence question with subcubic terms if the choices are free. Erdős's text also discusses a specific greedy rule. No assertion about its growth is made here. There is no conclusion about whether every infinite sequence has density zero or a convergent reciprocal sum. For the finite problem, the lower bounds of order $`\sqrt N`$ from earlier work are stronger than truncating this construction.

**Checks.** Written proof, self-checked. No independent review or Lean verification. Running `python3 check.py` from this directory checks 4,032 conditional bit permutations, all 4,095 nonempty selections of twelve late scales, and a finite construction with 1,023 increasing gaps. All 523,776 consecutive sums are distinct. The finite sample encounters 50,205 exclusions including 20,987 beyond the first per index and scale. The script tests the mechanism. The infinite quantifiers use the probability estimates in the proof.

## Remaining work

For finite sequences one possible route is to use residue information to constrain the difference of block lengths with less cost in the spread of the terms. Simply giving every term one residue modulo $`M`$ incurs spread at least $`(k-1)M`$ over $`k`$ terms, which competes with the gain of separating lengths modulo $`M`$. The opposite direction would need an obstruction to positive density that also works for nonperiodic, uneven gaps.
