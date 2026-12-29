# Bourin’s crossed-Heinz inequality

**Prior work (note added 29 November 2026).** Bourin's crossed-Heinz conjecture was proved in full by Yulong Tian and Jinli Xu, *A proof of Bourin's crossed-Heinz conjecture*, [arXiv:2611.35532](https://arxiv.org/abs/2611.35532), version 1 of 26 November 2026. Their Theorem 1.1 gives the inequality for positive semidefinite matrices of every order, every unitarily invariant norm and every exponent in $`(0,1)`$. That preprint appeared before the partial theorems in this folder were published on 27 November 2026, and it implies all of their inequalities. They are kept as later partial results and are no longer listed as progress on an open problem.

**Lean status:** none.

If both input matrices have all their eigenvalues in one positive interval whose upper endpoint is at most √2 times its lower endpoint, Bourin’s crossed-Heinz inequality holds for every $`0\lt t\lt1`$ and every unitarily invariant norm, in every finite dimension. The proof gives the leading deficit for each sum of the largest singular values, including at repeated eigenvalues. It also identifies the ranks at which equality persists for every positive-definite shift. [Tian and Xu, version 3](https://arxiv.org/pdf/2611.35532v3) prove the unrestricted inequality.

A second dimension-free theorem gives a quantitative neighbourhood of every positive definite pair of equal matrices, including repeated eigenvalues and every interior exponent. [Theorem and rank equality](ARBITRARY-CENTRES.md) · [Sources and independent review](ARBITRARY-CENTRES-REVIEW.md) · [Rational checks](verify_arbitrary_centres.py)

For every prescribed rank, the largest normalized gap over all dimensions and exponents can be computed to any positive rational accuracy. The proof gives an explicit size bound for an actual matrix witness with positive gap. The full inequality implies that all the gaps vanish. [Computation theorem](EFFECTIVE-GAP.md) · [Dimension bound](FINITE-WITNESS.md) · [Review and exact checks](FINITE-WITNESS-REVIEW.md)

If one input has rank at most a prescribed integer, every strict violation occurs in a bounded order independent of its gap. At any fixed rational exponent the full bounded-input-rank question is exactly decidable across all finite dimensions and all unitarily invariant norms. One input of rank at most one satisfies the inequality for every exponent and norm. [Exact finite reduction](FIXED-INPUT-RANK.md) · [Independent review and checks](INPUT-RANK-REVIEW.md)

[Dimension-free spectral interval](UNIFORM-BAND.md) · [Asymptotic deficit on every common-shift ray](COMMON-SHIFT.md) · [Independent review and comparison with prior work](SHIFT-REVIEW.md) · [Exact arithmetic checks](verify_common_shift.py) · [Bourin’s Question 4](https://arxiv.org/pdf/0805.1954#page=6) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/214)
