# Separable and super-reflexive spaces have packing and covering constant below 2

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**No separable normed space and no super-reflexive space has simultaneous packing and covering constant 2. This answers both questions in [Problem 7.5](https://arxiv.org/pdf/2602.12934v2.pdf#page=38) of De Bernardi, Russo, Sezgek and Somaglia in the negative.**

For a normed space $`X`$, the constant $`\gamma(X)`$ is the infimum of the $`r`$ for which some set $`D\subseteq X`$ has all distances at least 2 and comes within $`r`$ of every point of $`X`$. In other words, unit balls centred at $`D`$ do not overlap, and balls of radius $`r`$ cover the space. Every maximal packing gives $`\gamma(X)\le2`$. The source paper builds reflexive spaces of density at least $`\omega_\omega`$ with $`\gamma(X)=2`$, so for them no packing does better than an arbitrary maximal one. The paper also shows $`\gamma(X)\lt2`$ when the norm of $`X`$ is itself uniformly convex. It asks whether a separable or super-reflexive space can have $`\gamma(X)=2`$.

## Results

1. If $`X`$ is a separable normed space, then $`\gamma(X)\lt2`$. If in addition its completion contains $`c_0`$, then $`\gamma(X)\le16/9`$.
2. If $`X`$ is a super-reflexive Banach space, of any density, then $`\gamma(X)\lt2`$. If $`X`$ is infinite-dimensional and $`\Delta`$ is the modulus of convexity of any equivalent uniformly convex norm, then $`\gamma(X)\le2-\Delta(1/3)/20`$.
3. For infinite-dimensional Banach spaces the same bounds hold for the lattice constant $`\gamma^*(X)\ge\gamma(X)`$, where $`D`$ must be a subgroup.
4. If $`K`$ is a nonempty compact metrisable space, then $`\gamma^*(C(K))=1`$. This is the metrisable case of [Problem 7.3](https://arxiv.org/pdf/2602.12934v2.pdf#page=38).

No bound below 2 works for all separable spaces at once, since $`\gamma(\ell_p)=2^{1-1/p}`$ tends to 2.

## How the proof works

The set $`D`$ is built greedily. When a point $`x`$ is farther than $`2-\varepsilon`$ from the current set, we add $`x+d`$ for a displacement $`d`$ of length just below 2.

- **One blocking point is harmless.** If only one point of the current set is too close to $`x\pm d`$, a small extra push away from it restores distance 2. So it is enough to find displacements that are never blocked by two different points.
- **Super-reflexive spaces.** Choose displacements whose distance from everything built so far is nearly maximal in an equivalent uniformly convex norm. Two blocking points would produce a midpoint that is too short.
- **Separable spaces, first case.** Suppose $`X`$ has no copy of $`c_0`$. If no good sequence of displacements exists, Nash-Williams' partition theorem gives bounded cubes $`z+\sum\epsilon_iw_i`$ with long edges, organised in trees of every countable rank. In a separable space this forces an infinite cube, hence a copy of $`c_0`$.
- **Separable spaces, second case.** If $`X`$ contains $`c_0`$, take random signs on a long block of an almost isometric $`c_0`$ basis. Points already in the set differ in many coordinates, so with positive probability at most one of them blocks.

[PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-packing-constant/PROOF.md) proves results 1, 2 and 4. [LATTICE.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-packing-constant/LATTICE.md) proves result 3 by running the same greedy step with a discrete group. Sources and the prior-art search are in [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-packing-constant/SOURCES.md), and the independent readings are recorded in [REVIEW.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-packing-constant/REVIEW.md).

## Scope

The result does not cover nonseparable spaces that are not super-reflexive. Whether $`\gamma(X)=2`$ can occur for a space of density between $`\omega_1`$ and $`\omega_n`$ is not addressed. This argument leaves out the nonmetrisable case of Problem 7.3. The [separate work on sums with ℓ₁](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/l1-sums-packing-constant/README.md) answers Problems 7.1 and 7.2.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves every numbered statement in both proofs. For $`\gamma(\ell_p)`$ it proves the lower bound, which suffices to rule out a common bound below 2 for separable spaces. The written proof uses no computation. It relies on published theorems of Enflo, Nash-Williams, Bessaga–Pełczyński and James. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3261).
