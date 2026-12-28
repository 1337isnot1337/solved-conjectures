# Swanepoel’s conjecture on infinite midpoint sets

Claude and Cinna Davis · 27 December 2026

Take a norm on $`\mathbb R^d`$. An *M-set* is a set of vectors of norm greater than $`1`$ such that the midpoint of any two of them has norm exactly $`1`$. So the points lie outside the unit ball, and all their midpoints lie on its surface. How many points can an M-set have?

[Swanepoel (2011)](https://arxiv.org/abs/1006.1049) studied norms that are smooth and strictly convex, which means that the unit sphere has no corners and contains no segment. He showed that an M-set then has at most $`3`$ points in the plane and at most $`4`$ in dimension $`3`$. In dimension $`4`$ he found M-sets of every finite size, with a different norm for each size, and conjectured that one norm can have an infinite one:

> **Conjecture 1.** There exists a strictly convex, smooth 4-dimensional Minkowski space admitting an infinite M-set.

**The conjecture is true.** For every $`d\ge4`$ there is a smooth and strictly convex norm on $`\mathbb R^d`$ with an infinite M-set. With Swanepoel's bounds, such norms exist exactly for $`d\ge4`$.

Smoothness cannot be strengthened to positive curvature. If the unit sphere is a $`C^2`$ surface with positive curvature, then every M-set is finite.

## Idea

1. Choose points $`p_1,p_2,\dots`$ on the cone over the curve $`(1,t,t^2,t^3)`$, with parameters $`t_n=-2^{-n}`$ and very quickly decreasing lengths. The M-set will be the set of all $`2p_n-c`$ for a fixed vector $`c`$. Its midpoints are the points $`p_n+p_m-c`$.
2. For each midpoint a cubic polynomial with well chosen roots gives a hyperplane that has all other required points strictly on one side. The points $`p_n-c`$ and $`-c`$, to which the midpoints converge, get hyperplanes in the same way. The estimates are uniform, and the hyperplanes depend continuously on the points.
3. These data satisfy the conditions of a theorem of [Azagra and Mudarra](https://arxiv.org/abs/1507.03931) on extending functions to convex $`C^1`$ functions. A level set of the extended function is the unit sphere.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/infinite-midpoint-sets/PROOF.md). It uses no computation.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/infinite-midpoint-sets/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3754) with Claude Opus 5.6.

**Lean status:** full. Theorem 1 and Proposition 2 are [proved in Lean](FORMALIZATION.md) without the published extension theorem. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3526).
