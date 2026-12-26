# Erdős’s square-modulus density question

Choose any set of integers $`m\ge2`$ and, for each one, an integer width $`0\le w_m\lt m^2`$. Ask whether almost every positive integer $`n`$ has a representation $`n=a m^2+b`$ with $`a\ge1`$ and $`0\le b\lt w_m`$.

**Almost every integer has a representation exactly when $`\sum_m w_m/m^2`$ diverges.** In the convergent case the exceptions have a positive natural density. In the divergent case almost every integer has at least any prescribed fixed number of distinct hitting bases. At width $`m`$ this proves the reciprocal-sum criterion proposed by Erdős in 1979.

The proof allows the bases to share arbitrarily large factors. If two hits force the same offset $`b`$, each quotient must contain a particular square factor. Discarding quotients with large square factors costs little and makes the remaining correlations summable. A quantitative bound controls the number of hits in finite intervals. A strong law gives an error estimate for random consistent residues and, by a finite change of variables, one-sided rational approximation with square denominators. The audit also derives qualitative coverage from earlier work on the Duffin–Schaeffer conjecture.

[Proof and quantitative estimates](proof.md) · [Source and audit](audit.md) · [Finite cross-checks](check.py)

## Scope

This answers the **almost-all** question in [problem 3 on page 68](https://users.renyi.hu/~p_erdos/1979-22.pdf#page=2), including the strict printed endpoints and arbitrary widths in (3). A single interval containing every residue gives eventual representation by itself. The [prime-only problem](https://www.erdosproblems.com/676), eventual coverage with all integer bases, and a power saving for the exceptional count are separate questions.

**Lean status:** full. [`Erdos676SquareDensity.lean`](../../lean/Conjectures/Erdos676SquareDensity.lean) proves the density criterion (Theorem 1) for arbitrary widths, including the divergent case, using only the standard axioms. [`Erdos676Concentration.lean`](../../lean/Conjectures/Erdos676Concentration.lean) proves the quantitative concentration, the strong law for random consistent residues and the approximation statement for almost every real number. No theorem is assumed. See the [formalization scope](FORMALIZATION.md).

**Verification.** Written proof with finite cross-checks. No independent mathematical review.

If you use this result, please credit the authors and cite [Cinna Davis’s project](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-676-square-density/proof.md). Please credit Paul Erdős for the questions.

## Prove2Me submissions

- [Uniform concentration of square-modulus hit counts](../../integrations/prove2me/missions/erdos-676-square-density/goal.lean) · [@vincentmele](https://prove2.me/submissions/4bd216fe-4e12-407f-8527-cec8d156c0ab) · 2026-12-23 · [Lean proof](../../integrations/mission-proofs/live/erdos-676-square-density.lean)

  For each minimum multiplier a₀ ≥ 1 the finite concentration bound controls the fraction of integers from 1 to X whose square-modulus hit count differs from mass M ≥ 1 by at least ηM, uniformly over finite sets of bases m ≥ 2, widths 0 ≤ wₘ ≤ m² and 0 < η ≤ 1. @vincentmele ported @FarzanAhmedHossain’s Lean work on the square-modulus density criterion with Claude Opus 5.5 and the concentration estimate with Claude Opus 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/1c89e082fa817b82afa03e3e64b2510eb4d776d7/lean/Conjectures/Erdos676Concentration.lean) · [Initial bound](https://github.com/1337isnot1337/solved-conjectures/blob/b521d75d76acaef40f52282f3d6c088567981b7e/lean/Conjectures/Erdos676SquareDensity.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
