# Level sets of Green's function need not stay linearly accessible in space

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

A domain in $`\mathbb R^n`$ is linearly accessible if every point outside it is the starting point of a ray that does not meet the domain.

**Theorem.** For every $`n\ge3`$ there are a linearly accessible domain $`D\subset\mathbb R^n`$, a point $`x_0\in D`$ and an open interval of numbers $`t>0`$ such that $`\{x\in D:g(x,x_0)>t\}`$ is not linearly accessible. Here $`g(\cdot,x_0)`$ is Green's function of $`D`$ with pole $`x_0`$.

J. Lewis asked whether these sets are always linearly accessible when $`D`$ is, and noted that this is true in the plane. This is [Problem 7.48](https://arxiv.org/pdf/1809.07200v2#page=176) in *Research Problems in Function Theory* by Hayman and Lingham, and the 2018 edition reports no progress. The answer is no in every dimension from 3 on.

## The proof

* **The domain.** Take two thin plates in parallel hyperplanes at distance $`2d`$. Each plate is long in one direction only, and the two directions are perpendicular. Seen from above they form a plus sign. The domain is the complement of the two plates. Each plate is a union of lines, so the domain is linearly accessible.
* **The gap.** Green's function vanishes on the plates. In the middle of the gap between them it is at most a constant times $`e^{-\pi/(4d)}`$.
* **The rays.** A ray from the middle of the gap has to leave the gap. Outside it, at most one plate is near. The ray starts at distance $`d`$ from the hyperplane of this plate, so it cannot stay very close to the plate. At some point its distance from the plate is at least $`d/5`$, and there Green's function is at least a constant times $`d`$.
* **The conclusion.** For small $`d`$ the second value is larger than the first. For all $`t`$ between them, the middle of the gap lies outside $`\{g>t\}`$, but every ray from it meets this set.

The domain can also be chosen bounded, or with a boundary of class $`C^{1,1}`$.

## Verification

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linearly-accessible-green-levels/PROOF.md) is complete and uses no computation. There is no Lean formalization. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linearly-accessible-green-levels/REVIEW.md) describes the independent readings, a numerical check and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3416).
