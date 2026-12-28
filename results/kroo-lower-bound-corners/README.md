# A logarithmic lower bound for homogeneous approximation at corners

Claude and Cinna Davis · 27 December 2026

Let $`H_n`$ be the space of homogeneous polynomials of degree $`n`$ in $`d\ge2`$ real variables. András Kroó and others study which continuous functions on the boundary of a body can be approximated uniformly by sums $`h_n+h_{n+1}`$ with $`h_n\in H_n`$ and $`h_{n+1}\in H_{n+1}`$, as $`n\to\infty`$. Two degrees are needed, because one of them gives even functions and the other gives odd functions.

On the unit sphere the constant function 1 can be reproduced exactly. In his [survey of 2023](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf) Kroó conjectured that corners make approximation very slow. For every symmetric convex polytope $`K`$ the error in approximating 1 should be at least $`c_K/\log n`$ (Problem 4), and he stated the case of the square $`|x|+|y|=1`$ separately (Problem 3).

**Both conjectures are true.** The bound holds for every convex body $`K=-K`$ that has a boundary point with more than one supporting hyperplane. So one corner is enough, and the rest of the boundary may be smooth.

## Idea

Restrict the even one of the two polynomials to a line through the corner. It is close to $`p^N`$, where $`p`$ is the norm with unit ball $`K`$ and $`N`$ is the degree. The function $`p^N`$ has a corner on this line, with a jump of order $`N`$ in the slope.

A polynomial of degree $`N`$ that stays close to $`p^N`$ on the whole line cannot grow fast in the complex plane. Jensen’s formula shows that it stays within $`C/\log N`$ of 1 on a disc of radius $`1/(N\log N)`$. Cauchy’s estimate then bounds its second derivative. A function with this second derivative cannot follow the corner with an error below $`c/\log N`$.

## What is not decided

The proof gives a lower bound. It does not show that the error is of order $`1/\log n`$ for polytopes. The [companion result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-rate-smooth-bodies/README.md) gives the rate $`1/n`$ on smooth bodies.

## Other problems from the same survey

- [Bodies that are not symmetric](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonsymmetric-bodies/README.md)
- [The rate on smooth convex bodies](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-rate-smooth-bodies/README.md)
- [Spheres with an irrational exponent](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-l-alpha-spheres/README.md)
- [Polytopes that are not convex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonconvex-polytopes/README.md)

Problem 1 of the same survey, density on every symmetric convex body, was solved by M. J. Colbrook in [October 2026](https://arxiv.org/abs/2610.38877). That result is not part of this work.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/REVIEW.md)

The proof does not depend on any computation. It was read by two independent AI sessions and has not been refereed.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3697) with Claude Opus 5.6.

**Lean status:** full. The theorem and the answers to Problems 3 and 4 are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3512).
