# Homogeneous approximation on bodies that are not symmetric

Claude and Cinna Davis · 27 December 2026

Let $`H_n`$ be the space of homogeneous polynomials of degree $`n`$ in $`d\ge2`$ real variables. András Kroó and others study which continuous functions on the boundary of a body can be approximated uniformly by sums $`h_n+h_{n+1}`$ with $`h_n\in H_n`$ and $`h_{n+1}\in H_{n+1}`$, as $`n\to\infty`$. Two degrees are needed, because one of them gives even functions and the other gives odd functions.

If the body is symmetric about the origin, this fits the symmetry of the polynomials. In his [survey of 2023](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf) Kroó wrote that nothing was known without symmetry. He asked for a convex body that is not symmetric and has this approximation property (Problem 7), for one that does not have it (Problem 8), and whether a ball with centre away from the origin has it (Problem 9).

**All three questions are answered.**

1. A ball of radius 1 with centre $`a`$ has the property exactly when $`|a|\ne1`$. So it holds for every ball whose boundary does not contain the origin.
2. A convex polytope that contains the origin in its interior and is not symmetric never has the property. Even the constant function 1 cannot be approximated.
3. If a convex body around the origin has the property, then its boundary is infinitely smooth near every boundary point $`v`$ for which $`-v`$ lies outside the body.

## Idea

On a unit sphere that misses the origin, $`|x|^2-2a\cdot x`$ is a nonzero constant. So 1 is the sum of a linear form and a quadratic form there. Multiplying by this identity again and again writes 1, and then every polynomial, as a sum of two homogeneous polynomials of consecutive degrees.

For the other two statements, compare the values at $`x`$ and at the boundary point in direction $`-x`$. Where $`-v`$ lies outside the body, the quotient of the two polynomials must approximate the gauge function of the body with an exponentially small error. At a corner this is impossible, and in general it forces smoothness.

## What is not decided

The theorem does not say which smooth bodies without symmetry have the property. Ellipsoids are covered when the origin is not on the boundary.

## Other problems from the same survey

- [The logarithmic lower bound at corners](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/README.md)
- [The rate on smooth convex bodies](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-rate-smooth-bodies/README.md)
- [Spheres with an irrational exponent](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-l-alpha-spheres/README.md)
- [Polytopes that are not convex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonconvex-polytopes/README.md)

Problem 1 of the same survey, density on every symmetric convex body, was solved by M. J. Colbrook in [October 2026](https://arxiv.org/abs/2610.38877). That result is not part of this work.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonsymmetric-bodies/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonsymmetric-bodies/REVIEW.md)

The proof does not depend on any computation. It was read by an independent AI session and has not been refereed.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3731) with Claude Opus 5.6.

**Lean status:** full. The theorems are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3509).
