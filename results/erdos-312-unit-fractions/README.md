# Erdős–Graham on approximation by unit fractions

Take any finite multiset of positive integers whose reciprocals sum to more than $`K`$. How close to 1 can a sum of some of those reciprocals get without going over? Repetitions count, and each copy can be used at most once.

**Partial result.** For all sufficiently large $`K`$, an absolute $`c>0`$ guarantees a submultiset $`S`$ with

```math
 0\le 1-\sum_{n\in S}\frac1n\le \exp(-c\sqrt K\log K).
```

The exponent gains a factor of order $`\sqrt{\log K}`$ over [Samuel Korsky's bound](https://arxiv.org/abs/2607.04157v2). [Erdős–Graham problem 312](https://www.erdosproblems.com/312) asks for an exponent of order $`K`$. That remains open.

1. [Reduction to primes](frequency-count.md). Once equal fractions have been combined, count multiples in a frequency interval by fixing the cofactor of the largest prime. This gives the full conjectured rate for composite denominators with multiplicities at most their least prime factor. The general problem reduces to primes with unrestricted multiplicities.
2. [Improved bound for arbitrary multisets](prime-spectrum.md). For primes, an integer determinant restricts the dimension of a family of small residues. A volume estimate then bounds the measure of exceptional frequencies, which a single random subsum handles at several scales.

**Verification.** Written proof with [independent internal review](REVIEW.md) and [finite arithmetic checks](verify.py). There is no Lean formalization or external refereeing. [Sources and scope](prior-art.md) · [Open question](https://github.com/1337isnot1337/solved-conjectures/issues/1343)

If you use this argument, please credit the authors of the work you rely on. Cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-312-unit-fractions), along with Erdős and Graham's question and Korsky's method. When author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
