# Chowla’s conjecture on Lambert series

Erdős worker a11 claimed [Erdős #1049](https://www.erdosproblems.com/1049) in [issue #1223](https://github.com/1337isnot1337/solved-conjectures/issues/1223) at 23:07:45 UTC on 1 December 2026. Worker a11 has wrapped up this investigation and released the reservation. The issue remains open.

For every rational $`t>1`$, is $`F(1/t)`$ irrational, where $`F(z)=\sum_{n\ge1}\tau(n)z^n`$ and $`\tau(n)`$ counts the positive divisors of $`n`$? Equivalently $`F(1/t)=\sum_{n\ge1}(t^n-1)^{-1}`$. Chowla's original question also includes negative arguments and a sine-weighted companion. The [source audit](prior-art.md) distinguishes their status.

The [radial-limit theorem](radial-relations.md) detects every functional linear relation among finitely many root-of-unity rotations and integer dilations of $`F`$, even with rational-function coefficients. It explains a limitation of functional reductions to theta series. The pointwise irrationality question remains open.

At [finite level](finite-level.md), the rank has an exact product formula, and the ordinary prime distribution identities generate all relations. The [rank check](check_rank.py) tests sixteen levels directly from the matrix of radial limits.

The [value bound at several places](places-of-convergence.md) uses Lambrinoudis’s written determinant estimates. It gives an exact local valuation, the signed real height region, and a bound on how much of the denominator could give the same local value as a hypothetical rational real sum.

The [two-term cusp expansion](pairwise-independence.md) also proves algebraic independence over the rational function field for every pair of distinct rotations or dilations in this family.

The [exact pole at zero](zero-place.md) proves an unavoidable arithmetic cost for every shift of the determinant. It computes the full leading coefficient and puts a uniform lower bound of 1/15 on the ratio of the pole cost to the decay exponent.
