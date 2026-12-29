# The projective Banach–Mazur distance does not separate polytopes

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**Any two polytopes of the same dimension have projective Banach–Mazur distance 1, and so do any two convex bodies with a boundary of class $`C^2`$. This answers two questions of Lassak and Szarek from November 2026 in the negative.**

## The questions

The Banach–Mazur distance $`d_{BM}(C,D)`$ of two convex bodies is the least $`\lambda`$ such that $`C`$ fits between an affine image of $`D`$ and a copy of this image enlarged by the factor $`\lambda`$. It is 1 exactly when the bodies are affinely equivalent. In their [survey](https://arxiv.org/pdf/2611.21947v1.pdf#page=66), Lassak and Szarek also allow projective maps, applied to both bodies. They call the infimum of the possible $`\lambda`$ the projective Banach–Mazur distance $`d_\pi(C,D)`$ and ask:

- [Problem 43](https://arxiv.org/pdf/2611.21947v1.pdf#page=67): is $`d_\pi(C,D)=d_{BM}(C,D)`$ if $`C`$ and $`D`$ are centrally symmetric?
- Problem 44: is the infimum always attained?
- Problem 45: what is the largest value of $`d_\pi`$ in the plane, and in higher dimensions?

## Results

1. Two $`n`$-dimensional polytopes always have $`d_\pi=1`$. So do two bodies in $`\mathbb R^n`$ with $`C^2`$ boundaries. The infimum is attained in these cases only if the bodies are projectively equivalent.
2. The square and the regular hexagon therefore answer Problems 43 and 44 in the negative for $`n=2`$. In dimension $`n\ge3`$ one can take the cube and the cross-polytope.
3. In the sense of Baire category almost all pairs of convex bodies have $`d_\pi=1`$. The same holds for pairs of symmetric bodies.
4. $`d_\pi`$ does not satisfy the triangle inequality.
5. In every dimension $`n\ge2`$ there are two symmetric bodies that are projectively equivalent but not affinely equivalent. So Problem 43 has a negative answer even when the infimum is attained.

For Problem 45 we show only that the maximum exists and is at least $`n`$, and that it is $`n`$ among polytopes and bodies with $`C^2`$ boundaries.

## How the proof works

**Zooming in on a boundary point.** Take a boundary point $`q`$ of $`C`$ and a hyperplane outside $`C`$ that is very close to $`q`$. A projective map that sends this hyperplane to infinity enlarges the part of $`C`$ near $`q`$ and shrinks the rest to a small set.

**Limits.** If $`q`$ is a point with positive curvature, then $`C`$ looks like a paraboloid there, and the images converge to an ellipsoid. If $`q`$ is a vertex of a polytope, the images converge to a pyramid over a polytope of lower dimension. Repeating this gives a simplex. So all polytopes come arbitrarily close to a simplex, and hence to each other.

**The last example.** In the unit ball take a sequence of points on the boundary that is invariant under a hyperbolic translation. In the plane the points are $`(\tanh s,\pm1/\cosh s)`$. For even integers $`s`$ and for odd integers $`s`$ their convex hulls are both symmetric, and a projective map exchanges them. An affine map between them would have to be a rotation or a reflection, and this is impossible.

## Scope

- The answer to Problems 43 and 44 is complete for every $`n\ge2`$. In dimension 1 all bodies are segments.
- Problem 45 remains open. In the plane the open part concerns only pairs in which one of the bodies has no projective images close to a triangle and none close to a disc.
- That projective maps can turn a body with a point of positive curvature almost into a ball has been known since Benzécri (1960).

## Files

- [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/projective-banach-mazur-distance/PROOF.md): the complete proof.
- [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/projective-banach-mazur-distance/SOURCES.md): the sources and the search for earlier work.

There is no Lean formalization.
