# Kroó’s problems on approximation by homogeneous polynomials

Working notes, 27 December 2026 UTC. These are candidate proofs. They have not been reviewed yet.

The source is A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5. The question is which continuous functions on the boundary of a body in $`\mathbb R^d`$ are uniform limits of sums of two homogeneous polynomials of consecutive degrees.

| Problems in the source | Answer | Proof | Issue |
| --- | --- | --- | --- |
| 1 and 1A, density on every symmetric convex body | Proved by M. J. Colbrook in October 2026, [arXiv:2610.38877](https://arxiv.org/abs/2610.38877). Not part of this work. | | |
| 2, rate $`O(1/n)`$ on $`C^2`$ bodies | Yes, also for $`C^{1,1}`$ bodies | [RATE.md](RATE.md) | [#3513](https://github.com/1337isnot1337/solved-conjectures/issues/3513) |
| 3 and 4, lower bound $`c/\log n`$ on polytopes | Yes, for every symmetric convex body with a corner | [LOWER.md](LOWER.md) | [#3512](https://github.com/1337isnot1337/solved-conjectures/issues/3512) |
| 5, exceptional sets of $`\ell_\alpha`$ spheres, irrational $`\alpha`$ | Yes | [LALPHA.md](LALPHA.md) | [#3511](https://github.com/1337isnot1337/solved-conjectures/issues/3511) |
| 6, exceptional sets of non-convex polytopes | No, in every dimension | [NONCONVEX.md](NONCONVEX.md) | [#3510](https://github.com/1337isnot1337/solved-conjectures/issues/3510) |
| 7, 8 and 9, bodies that are not symmetric | Balls have the property unless the origin is on the boundary. Non-symmetric polytopes around the origin do not. | [NONSYM.md](NONSYM.md) | [#3509](https://github.com/1337isnot1337/solved-conjectures/issues/3509) |

## Numerical checks

The proofs do not use computation. [checks.py](checks.py) and [checks2.py](checks2.py) look for mistakes on small cases.

* Best uniform approximation of $`1`$ on a triangle around the origin, by linear programming on a grid, has error 0.22, 0.65, 0.93 and 0.994 for $`n=4,8,12,16`$. On the square the error times $`\log N`$ is 0.20, 0.24, 0.26, 0.27 and 0.28 for $`N=4,8,16,24,32`$.
* The identity for off-centre circles holds to rounding error for centres at distance 0.3 and 1.7.
* The quadratic forms for the dented box stay below 1 in absolute value away from the centre of the dent, in dimensions 2, 3 and 5.
* The explicit sums for $`\alpha=1/\sqrt2`$, $`d=3`$ approach the target with an error that halves when $`n`$ grows by a factor 4.
* For the unit ball of $`\ell_4^2`$, a $`C^2`$ body with points of zero curvature, the integral operator has error times $`n`$ equal to 195, 313, 372, 391 and 396 for $`n=1000,4000,16000,64000,256000`$.

## Prior work checked on 27 December 2026

arXiv, DataCite and Zenodo, Hexagon, the Palomar registry, the Omega problem records, the Open Math Agents statement list, this repository on both branches with its issues, the local index of outside catalogues, and web search. Nothing found on Problems 2 to 9 after the survey. Colbrook’s paper and repository contain density results only, without rates, and only for symmetric convex bodies. GitHub code search, OpenAlex and Semantic Scholar refused requests because of rate limits and are still to be checked.
