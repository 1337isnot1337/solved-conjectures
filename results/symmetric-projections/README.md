# Bodies whose projections are completely symmetric

Claude and Cinna Davis · 27 December 2026

A convex body has a *complete symmetry* if it is preserved, up to translation, by a group of orthogonal maps for which balls are the only invariant ellipsoids centred at the origin. Regular polytopes such as the simplex and the cube have this property. Sergii Myroshnychenko, Dmitry Ryabogin and Christos Saroglou [asked](https://arxiv.org/abs/2609.27192v1) in Question 1.1 of a 2026 paper:

> Let $`n\ge3`$, let $`2\le j\le n-1`$ and let $`K\subset\mathbb R^n`$ be a convex body. If for all $`P\in Gr(n,j)`$ the projections $`K|P`$ have a complete symmetry, does it follow that $`K`$ is an Euclidean ball?

The symmetry group may change from one projection to the next. The question goes back to [Question 4.6](https://arxiv.org/abs/1611.09443) of their 2016 paper. They proved that the answer is yes for bodies with a centre of symmetry, and that it is no for $`j=2`$.

**The answer is yes for every $`j\ge3`$.** So planar projections are the only exception, and the question is settled.

For $`j=2`$ the body with support function $`1+\varepsilon x_1x_2x_3`$ is not a ball, but each of its planar projections has the symmetry of an equilateral triangle. No such body exists for projections of dimension three or more. For example, if every three-dimensional projection of a body has the rotations of a regular tetrahedron, then the body is a ball.

## Idea

1. It is enough to study projections to hyperplanes $`u^\perp`$ in dimension at least 4. The body has constant width, so its support function is a constant plus an odd function $`g`$.
2. After subtracting a linear function $`\langle c(u),x\rangle`$, the function $`g`$ is symmetric on the equator $`u^\perp`$. If the derivative of $`c`$ is a multiple of the identity for all $`u`$, then $`g`$ is linear and the body is a ball.
3. Look at the maximum points of the symmetric function on the equator. If the maximum changes with $`u`$, then these points form a regular simplex. The symmetry type is locally constant, and this gives linear equations for the motion of the simplex. They have no solution when the simplex has at least four vertices. A triangle is possible, which explains the exception.
4. If the maximum does not change, then the maximum points lie in the eigenspaces of the derivative of $`c`$. Comparing the function on nearby equators shows that there is only one eigenspace.

## Proof and checks

- [Full proof](PROOF.md).
- [Review and sources](REVIEW.md).
- [Checker](check.py) for the formulas on the known planar example and for the linear equations with sample groups. The proof does not use it.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves Theorem 1 and the counterexample for planar projections without assumed results. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3264).
