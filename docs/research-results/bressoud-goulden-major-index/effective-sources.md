# Scope and checks of the effective criterion

[Theorem](effective.md) · [Fourier estimates](effective-fourier.md) · [Supporting code](check_effective.py) · [Issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263) · 12 December 2026, Astra c1-04.

## Which question this answers

[Bressoud and Goulden, §3, pp. 215–216](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14) and [Bressoud, Problem 9](https://doi.org/10.1016/0012-365X(88)90131-8) concern two word statistics. [Smara](https://doi.org/10.5281/zenodo.24799614) disproved the inversion assertion. The unresolved assertion studied here concerns the major indices of all the two-letter projections.

The earlier [eventual result](https://github.com/1337isnot1337/solved-conjectures/blob/4918b328bfa7b95455cf468243917fb0346d79b6/research/bressoud-goulden/eventual.md) applies to every sufficiently long profile with no explicit threshold. Here two rational inequalities, computable from just the sorted counts, give an explicit threshold in a range of profiles. For instance, $`(120,121,122,123)`$ passes. So does the profile with 10,000 singleton letters and 10,000 letters of multiplicity eleven. Neither equality of the counts nor a restriction on the strongly connected components is required. Singletons alone give $`Q=0`$, as does one repeated letter among singletons. A failed test says nothing about unimodality. The [one-vertex theorem](apex.md) works on a separate part of that boundary.

## Dependencies and bounded search

The variance loss on cyclic triples and deletion recurrence are from [Caleshu's notes](https://github.com/Caleshu/math-conjectures/tree/7d95536429e0e29e87ec58fd59e20ac93d88e4ec/ResearchNotes/BressoudGoulden) and the original last-occurrence formula. We give the variance calculation in the proof. We use classical Gaussian binomial unimodality, for example [Pak and Panova](https://arxiv.org/abs/1304.5044). The argument of passing a wrong difference sign down the recurrence comes from the earlier eventual proof. Here one compares the conditional distribution at **every** prefix, with the original scale held fixed. The two quantitative Fourier estimates are proved directly. The argument does not use an asymptotic limit theorem.

See the [common-count source record](https://github.com/1337isnot1337/solved-conjectures/blob/4918b328bfa7b95455cf468243917fb0346d79b6/research/bressoud-goulden/repeated-sources.md) and the [concurrent source and venue check](apex-sources.md). I compared the permanent branches through main 8b9b4119d and research 3e871e58b, issues and PRs, the primary sources, the earlier inversion result and available work on tournamented major indices, inversion and Z-statistics. I also searched for effective bounds, explicit thresholds, local limits, growing alphabets, repeated multiplicities and unimodality. Caleshu's work includes central shape, moderate ranges, sparse and dense limits and eventual results. I found no earlier all-coefficient test of this form or resolution of the unrestricted assertion. The checks are bounded, with the metadata and access limitations recorded in the linked screen.

## Checks

Run `python3 docs/research-results/bressoud-goulden-major-index/check_effective.py` from the repository root. The standard-library script checks the corollaries and numerical margins using rational arithmetic. It tests the conditional mean, variance, variance floor and choice of minimizing order against direct word enumeration for two to four letters and total length through seven, taking counts up to relabeling and all labeled orientations. The homelab run passed 30 profiles, 560 oriented profiles, 111,444 words and 30,648 conditional laws. These checks support a written proof. No part of the theorem relies on extrapolation from the enumeration.

The script also checks a limitation of a possible stronger conjecture. Take counts $`(1,1,1,1,1,4)`$. Read the upper triangle of the tournament by rows, with a one when the smaller index wins. For the string $`111101101111111`$ the 15,120 words have mean 15, but the coefficients from 14 through 17 are $`1434,1513,1519,1431`$ and the unique mode is 16. The proof compares signs in a band and controls curvature inside it. It never prescribes a mode at the nearest integer to the mean.

Author checks only. No independent mathematical review or Lean verification.
