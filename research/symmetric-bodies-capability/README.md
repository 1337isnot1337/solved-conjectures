# Lassak's conjecture on the capability of symmetric bodies in space

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**There is a centrally symmetric convex body $`M`$ in $`\mathbb R^3`$ such that no tetrahedron $`S`$ satisfies $`S\subset M\subset3S`$, where $`3S`$ is $`S`$ enlarged three times about the centre of $`M`$. This disproves a conjecture of Lassak from 1989.** An example is

```math
M=\{(x,y,z):\ x^4+y^4+z^4+(2x+3y+4z)^4\le1\}.
```

In fact the bodies with this property form a dense open set among all symmetric bodies. The same is true in every dimension $`n\ge2`$ with $`n`$ in place of 3.

## The question

Let $`M=-M`$ be a convex body in $`\mathbb R^n`$. How well can $`M`$ approximate an arbitrary convex body $`C`$, if $`C`$ may be moved by affine maps? Let $`d^{\mathrm{ctr}}(C,M)`$ be the least $`\lambda`$ such that $`M\subset C'\subset\lambda M`$ for some affine image $`C'`$ of $`C`$. Lassak called the supremum $`\xi_M`$ over all $`C`$ the capability of $`M`$.

A simplex $`C`$ always needs $`\lambda\ge n`$. So $`\xi_M\ge n`$. In the plane Lassak proved $`2\le\xi_M\le\sqrt2+1`$ and described all $`M`$ with $`\xi_M=2`$. For $`n=3`$ he conjectured $`\xi_M=3`$ for every $`M`$. The conjecture is [Problem 15](https://arxiv.org/pdf/2611.21947v1.pdf#page=33) in a survey of Lassak and Szarek of November 2026.

## Results

1. For the body $`M`$ above the simplex has $`d^{\mathrm{ctr}}(T,M)\gt3`$, so $`\xi_M\gt3`$.
2. In every dimension $`n\ge2`$ the symmetric bodies with $`d^{\mathrm{ctr}}(T,M)\gt n`$ are dense, and they form an open set.
3. If $`n\ge3`$, then $`d^{\mathrm{ctr}}(C,M)\lt2n-1`$ for all $`C`$ and $`M`$.

So the maximum $`\kappa_n`$ of $`d^{\mathrm{ctr}}`$ lies strictly between $`n`$ and $`2n-1`$ for every $`n\ge3`$. Before, $`n\le\kappa_n\le2n-1`$ was known. This is the minimum that [Problem 14](https://arxiv.org/pdf/2611.21947v1.pdf#page=33) of the survey asks for. The main part of Problem 14, the value of $`\kappa_n`$, remains open.

## How the proof works

**A rigid configuration.** If a simplex $`S`$ satisfies $`S\subset M\subset nS`$, then all its vertices $`v_j`$ are on the boundary of $`M`$, their sum is 0, and the plane through $`v_j`$ parallel to the opposite face supports $`M`$. So the simplex determines $`n+1`$ boundary points of $`M`$ together with the tangent planes there.

**Counting.** These are $`n(n+1)`$ conditions on $`M`$, but there are only $`n^2`$ parameters for a simplex with centre 0. By Sard's theorem a generic $`M`$ admits no such simplex.

**The explicit body.** If the norm of $`M`$ is the fourth root of a polynomial $`P`$, then the conditions for $`n=3`$ hold exactly when $`P`$ is even in each variable, for suitable linear coordinates. Then $`M`$ has a linear symmetry other than $`\pm1`$. But a sum of the fourth powers of four linear forms determines these forms up to signs. For the forms $`x,y,z,2x+3y+4z`$ only $`\pm1`$ is a symmetry.

**The upper bound.** Lassak's bound $`2n-1`$ comes from the position in which $`M`$ has the largest volume in $`C`$. We study the points of $`C`$ at distance $`2n-1`$ in this position. There are at most $`n`$ of them. If there are fewer than $`n`$, a small affine motion of $`M`$ improves the ratio. If there are $`n`$, then $`C`$ is a simplex, and another position gives the ratio $`2n-3`$.

## Scope

- The result for $`n=3`$ settles the conjecture in the negative. It does not describe the bodies with $`\xi_M=3`$.
- The bound $`\kappa_n\lt2n-1`$ comes from compactness. The proof gives no explicit improvement.
- For the explicit body a numerical computation gives $`d^{\mathrm{ctr}}(T,M)\approx3.006`$. For some random polytopes the value is about $`3.15`$. These numbers are not proved.
- We know the 1989 paper of Lassak only through the survey.

## Files

- [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/symmetric-bodies-capability/PROOF.md): the complete proof.
- [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/symmetric-bodies-capability/SOURCES.md): the sources and the search for earlier work.
- [REVIEW.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/symmetric-bodies-capability/REVIEW.md): the review record.
- [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/symmetric-bodies-capability/check.py): exact checks of three linear algebra steps. The proof does not depend on it.

There is no Lean formalization.
