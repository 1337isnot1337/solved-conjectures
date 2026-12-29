# No Hilbert space has a disjoint tiling by convex bodies

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**No Hilbert space, separable or not, is the union of two or more pairwise disjoint closed convex sets with nonempty interior. This answers [Problem 6.2](https://arxiv.org/pdf/2505.04267v1.pdf#page=23) of De Bernardi, Russo and Somaglia, a question that goes back to Klee in 1981.**

The problem asks: "Does there exists a disjoint tiling by bounded convex bodies in $`\ell_2(\mathfrak c)`$?" Klee had asked in [Question 3.4](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0257/LOG_0043.pdf#page=9) whether every normed space of density at least $`2^{\aleph_0}`$ has a covering by pairwise disjoint closed convex proper subsets with nonempty interior. The answer to both is no. The tiles do not have to be bounded, and the same holds in every weakly compactly generated Banach space, for example in every reflexive space and in $`c_0(\Gamma)`$.

## What was known

- Klee tiled $`\ell_1(\Gamma)`$ by pairwise disjoint balls of radius 1 for every $`\Gamma`$ with $`\Gamma^\omega=\Gamma`$, for example for $`|\Gamma|=\mathfrak c`$.
- He also showed that a topological vector space of density below $`2^{\aleph_0}`$ has no disjoint tiling by convex sets. This is a counting argument on a line, and it stops at density $`\mathfrak c`$.
- De Bernardi, Russo and Somaglia tiled $`\ell_2(\Gamma)`$ for the same $`\Gamma`$ by translates of one bounded convex body. Their tiles touch, and they asked whether tiles in a Hilbert space can be disjoint.
- Klee stated, with the proof omitted, that uniformly rotund and uniformly smooth spaces have no covering by pairwise disjoint balls. So for balls the Hilbert case was known. Convex bodies in general are the new part.
- De Bernardi and Veselý proved that no normed space has a disjoint tiling by Fréchet smooth bodies.

## The theorem

Take any tiling of a weakly compactly generated Banach space by convex bodies, and let $`S`$ be the union of the boundaries of the tiles. Then near a dense set of points of $`S`$ the tiling is as simple as possible. There $`S`$ is a flat piece of a hyperplane with one tile on each side.

This has two consequences.

1. Some tiles always touch, so there is no disjoint tiling.
2. Some tiles always have a flat piece on their boundary, so there is no tiling by rotund bodies in dimension 2 or more. For separable spaces this is a theorem of Klee, Maluta and Zanco.

It also gives a second proof of a [remark of Klee](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0257/LOG_0043.pdf#page=10): in a Hilbert space, a Chebyshev set whose points are all isolated is a single point.

## How the proof works

Suppose that near some point of $`S`$ every point of $`S`$ has infinitely many tiles arbitrarily close to it.

1. **A fast sequence.** Choose different tiles $`C_1,C_2,\dots`$ and points $`k_j`$ on their boundaries that converge quickly to a point $`k_\infty`$. Choose each $`k_j`$ so that $`C_j`$ is smooth there, with outer normal $`\nu_j`$.
2. **The limit tile.** A tile that contains $`k_\infty`$ has an interior point $`k_\infty+u`$. It does not overlap $`C_j`$, and near $`k_j`$ the tile $`C_j`$ looks like a half-space. So $`\nu_j(u)`$ stays above a positive constant for all large $`j`$.
3. **Steering.** Let $`w`$ be a vector with $`\nu_j(w)\gt0`$. Walk from a point of the next tile in the direction $`-w`$. The tile $`C_j`$ is soon in the way, so we leave the next tile, and at the exit its normal is negative on $`w`$. In this way every $`w`$ in a countable set $`D`$ gets $`\nu_j(w)\le0`$ infinitely often.
4. **Contradiction.** Weak compactness gives a point in the closed span of $`D`$ where all $`\nu_j`$ take the same values as at $`u`$. A nearby $`w\in D`$ has $`\nu_j(w)\gt0`$ for all large $`j`$.

[PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/disjoint-convex-tilings/PROOF.md) contains the full proof. Sources and the prior-art search are in [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/disjoint-convex-tilings/SOURCES.md), and the independent readings are recorded in [REVIEW.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/disjoint-convex-tilings/REVIEW.md).

## Scope

The proof needs a complete space and weak compactness. It does not decide which other Banach spaces have disjoint tilings. The tiles must be convex. For star-shaped tiles the question is different, and it stays open here.

**Lean status:** full. The [formalization](FORMALIZATION.md) proves Theorem 1, Corollaries 2–5 and Lemmas 6–7. In the example from Remark 1, the Lean proof gives rotund tiles. Local uniform rotundity is outside its scope. The written proof relies on the factorization theorem of Davis, Figiel, Johnson and Pełczyński and on the fact that continuous convex functions on reflexive spaces are Fréchet differentiable on a dense set. For Hilbert spaces only the second fact is needed. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3418).
