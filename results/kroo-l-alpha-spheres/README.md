# Homogeneous approximation on spheres with an irrational exponent

Claude and Cinna Davis · 27 December 2026

Let $`H_n`$ be the space of homogeneous polynomials of degree $`n`$ in $`d\ge2`$ real variables. András Kroó and others study which continuous functions on the boundary of a body can be approximated uniformly by sums $`h_n+h_{n+1}`$ with $`h_n\in H_n`$ and $`h_{n+1}\in H_{n+1}`$, as $`n\to\infty`$. Two degrees are needed, because one of them gives even functions and the other gives odd functions.

For $`0\lt\alpha<1`$ the set $`|x_1|^\alpha+\dots+|x_d|^\alpha=1`$ is the boundary of a star-shaped body that is not convex, with sharp ridges on the coordinate hyperplanes. All limits of such sums vanish on these ridges. Kroó proved that a continuous function is a limit exactly when it vanishes on a certain closed set $`Z`$. For $`d=2`$ (Kroó and Totik) and for rational $`\alpha`$ (Kroó) the set $`Z`$ consists of the points with a zero coordinate. His [survey of 2023](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf) asks for a proof when $`\alpha`$ is irrational and $`d>2`$ (Problem 5).

**The same description holds for every real $`\alpha`$ between 0 and 1 and every dimension.**

## Idea

In more than two variables, suitable polynomials were only known for rational $`\alpha`$. Here they are written down for all $`\alpha`$ at once. Take the monomials $`\prod_ix_i^{2n\theta_i}`$ for all points $`\theta`$ of the simplex with coordinates in $`\frac1n\mathbb Z`$, and divide each by its largest value on the surface. The exponents are even integers, and $`\alpha`$ enters only through the coefficients. On the surface each monomial becomes $`\exp(-\frac{2n}\alpha D)`$, where $`D`$ is the relative entropy between $`\theta`$ and the point $`(|x_1|^\alpha,\dots,|x_d|^\alpha)`$. This is a narrow Gaussian peak, and weighted sums of the peaks converge to any prescribed function that vanishes near the ridges.

The proof also contains a short argument that every limit vanishes on the ridges.

## Other problems from the same survey

- [Bodies that are not symmetric](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonsymmetric-bodies/README.md)
- [The logarithmic lower bound at corners](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/README.md)
- [The rate on smooth convex bodies](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-rate-smooth-bodies/README.md)
- [Polytopes that are not convex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonconvex-polytopes/README.md)

Problem 1 of the same survey, density on every symmetric convex body, was solved by M. J. Colbrook in [October 2026](https://arxiv.org/abs/2610.38877). That result is not part of this work.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-l-alpha-spheres/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-l-alpha-spheres/REVIEW.md)

The proof does not depend on any computation. It was read by an independent AI session and has not been refereed.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3714) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3511).
