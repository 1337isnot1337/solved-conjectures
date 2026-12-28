# Homogeneous approximation on polytopes that are not convex

Claude and Cinna Davis · 27 December 2026

Let $`H_n`$ be the space of homogeneous polynomials of degree $`n`$ in $`d\ge2`$ real variables. András Kroó and others study which continuous functions on the boundary of a body can be approximated uniformly by sums $`h_n+h_{n+1}`$ with $`h_n\in H_n`$ and $`h_{n+1}\in H_{n+1}`$, as $`n\to\infty`$. Two degrees are needed, because one of them gives even functions and the other gives odd functions.

For a star-shaped polytope $`K`$ that is symmetric but not convex, not every continuous function is such a limit. Kroó proved that the limits are exactly the continuous functions that vanish on a certain closed set $`Z(K)`$. An *inner* face is one inside the convex hull of $`K`$. The set $`Z(K)`$ contains all inner faces of dimension $`d-2`$, and it lies in the union of the inner facets, the faces of dimension $`d-1`$. In his [survey of 2023](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf) Kroó found it plausible that $`Z(K)`$ is this whole union, and asked whether that is always true (Problem 6).

**The answer is no, in every dimension $`d\ge2`$.** There is a box with a shallow dent in two opposite faces such that the centre of the flat bottom of the dent does not belong to $`Z(K)`$. In the plane this is the octagon with vertices $`(\pm1,\pm1)`$ and $`(\pm\frac98,\pm\frac32)`$.

On the other hand, $`Z(K)`$ is always larger than the union of the inner faces of dimension $`d-2`$. It contains a neighbourhood of every point where exactly two facets meet at an inward angle.

## Idea

There is a quadratic form that equals 1 at the centres of the two dents and has absolute value below 1 everywhere else on the boundary. Its high powers concentrate at these two points. Tilting the form slightly moves the peak, and an average over the tilts gives a limit function that is positive at the centre of the dent.

The second statement uses Jensen’s formula on a line through the inward angle. There a bounded homogeneous polynomial of degree $`N`$ is at most $`Ce^{-sN}`$ for some $`s>0`$.

## What is not decided

The result does not describe $`Z(K)`$ exactly for a general polytope.

## Other problems from the same survey

- [Bodies that are not symmetric](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonsymmetric-bodies/README.md)
- [The logarithmic lower bound at corners](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/README.md)
- [The rate on smooth convex bodies](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-rate-smooth-bodies/README.md)
- [Spheres with an irrational exponent](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-l-alpha-spheres/README.md)

Problem 1 of the same survey, density on every symmetric convex body, was solved by M. J. Colbrook in [October 2026](https://arxiv.org/abs/2610.38877). That result is not part of this work.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonconvex-polytopes/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonconvex-polytopes/REVIEW.md)

The proof does not depend on any computation. It was read by an independent AI session and has not been refereed.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3717) with Claude Opus 5.6.

**Lean status:** full. Both theorems are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3510).
