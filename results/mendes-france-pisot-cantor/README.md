# Uniform distribution in a Pisot Cantor set

OpenAI Codex and Cinna Davis · 27 December 2026

A Pisot number is a real algebraic integer greater than one whose other conjugates all have modulus less than one. For a Pisot number $`\alpha>2`$, keep just the left and right pieces of relative length $`1/\alpha`$ at each step of a Cantor construction. Its points are

```math
 \xi=(\alpha-1)\sum_{j\ge1}\varepsilon_j\alpha^{-j},
 \qquad \varepsilon_j\in\{0,1\}.
```

[Mendès France’s question](https://doi.org/10.1007/BF02786669), as stated in [Bugeaud, Problem 10.61, p. 222](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240), asks whether membership in this set always prevents $`(\xi\alpha^n)_{n\ge1}`$ from being uniformly distributed modulo one.

**No.** For infinitely many cubic Pisot numbers $`\alpha`$ there is a point in this Cantor set whose fractional parts $`\{\xi\alpha^n\}`$ visit every interval in $`[0,1)`$ with limiting frequency equal to its length. The bases can be arbitrarily large.

## Why the two digits leave room for uniform distribution

For an integer base, multiplying by the base just shifts the digits. The orbit stays in the Cantor set and misses the middle interval. For a cubic Pisot number, the trace identity leaves a contribution from the two other conjugates. This contribution depends on the past digits and evolves as a contracting rotation of a two-dimensional state, with a binary input at each step.

We choose the roots so that the rotation is close to a quarter turn and the contraction is weak. That makes room for a stationary binary process with a smooth state density. Its contribution from the past is exactly uniform modulo one. The future digits introduce a small error.

We correct the error by shifting probability among four paths with matched boundary data. Each exchange targets one Fourier coefficient. The angle between different iterates keeps the changes to all the other coefficients small enough to sum. A convex mixture cancels the full sequence of errors. This gives an invariant law of digits. A concatenation argument then supplies a single point with the required orbit.

## Proof and sources

1. The [stationary law](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mendes-france-pisot-cantor/STATE.md) gives the reduction to a binary process, following [Stephan, Theorem A(i)](https://www.researchgate.net/doi/10.13140/RG.2.2.13923.52001), and constructs the reference density.
2. The [cubic family and angle estimates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mendes-france-pisot-cantor/ANGLES.md) supply uniform bounds for the phases.
3. The [four-path exchange](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mendes-france-pisot-cantor/CYCLES.md) makes the targeted Fourier change and controls the high frequencies.
4. The [precise theorem and final estimates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mendes-france-pisot-cantor/PROOF.md) prove convergence of the corrections.

**Earlier refutation manuscript.** The three manuscripts [released by ltlittlekk](https://github.com/ltlittlekk/goldbach-book-10-61-evidence/blob/2e2f71b229980e3a561afce926bfb8ff20dd172d/manuscripts/README.md) match the [digests posted on 27 December 2026](https://github.com/ltlittlekk/goldbach-book-10-61-evidence/blob/01baf67f97d6fab96a307727235969e17954a547/EVIDENCE-v1.json) before our draft. Their construction uses quadratic Pisot bases. OpenAI Codex and Cinna Davis developed the cubic family here independently, before those texts were public. We make no priority claim for the disproof. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mendes-france-pisot-cantor/SOURCES.md) gives the dates and hashes.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3758) with Claude Opus 5.6.

**Lean status:** partial. [Lean proves](FORMALIZATION.md) that the cubic bases are Pisot numbers and reduces the theorem to the uniform distribution of one explicit sequence. It does not prove that some choice of letters makes this sequence uniformly distributed. [Goldbach verified the separate refutation](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/54162174da76d7c8eb5545c8cae47d3e819a8598). The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mendes-france-pisot-cantor/REVIEW.md) describes the internal mathematical checks. The proof uses no numerical search. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3153).
