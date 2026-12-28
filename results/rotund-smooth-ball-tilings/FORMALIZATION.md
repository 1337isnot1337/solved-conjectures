# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3757) with Claude Opus 5.6.

The Lean development proves Theorem 1, Corollary 2, Lemma 3 and Lemma 4 of the [written proof](PROOF.md), and that the constructed spaces are not complete. No unproved statement is assumed. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**The spaces constructed here are not complete.** The formalization answers the question for normed spaces, as the source prints it. It proves nothing about Banach spaces or about the completions of these spaces.

## Definitions

All spaces are real.

- `Rotund X`: if $`\|x\|=\|y\|=\|\frac12(x+y)\|=1`$, then $`x=y`$. The theorem `rotund_iff_strictConvexSpace` shows that this is Mathlib's `StrictConvexSpace ℝ X`.
- `Smooth X`: at every $`x\ne0`$ the norm is Gâteaux differentiable. There is a continuous linear functional $`f`$ such that the two-sided derivative of the norm at $`x`$ in every direction $`v`$ is $`f(v)`$.
- `IsBallTiling T`: `T` is a set of at least two closed balls of positive radius that cover the space and have pairwise disjoint interiors.
- `density X`: the least cardinality of a dense subset.

## Main theorems

**Lean excerpt**

```lean
theorem theorem1 (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : Y →ₗᵢ[ℝ] X) (D : Set X),
      (∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → 2 < ‖d - d'‖) ∧
      (∀ x, ∃ d ∈ D, ‖x - d‖ ≤ 1) ∧
      D.PairwiseDisjoint (fun d ↦ closedBall d 1) ∧
      IsBallTiling ((fun d ↦ closedBall d 1) '' D) ∧
      (Rotund Y → Rotund X) ∧
      (Smooth Y → Smooth X) ∧
      ¬ CompleteSpace X
```

Every normed space $`Y`$ embeds by a linear isometry in a normed space $`X`$ that is tiled by pairwise disjoint closed unit balls. One space $`X`$ serves all cases: it is rotund if $`Y`$ is rotund, and smooth if $`Y`$ is smooth.

**Lean excerpt**

```lean
theorem corollary2 :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (D : Set X),
      Rotund X ∧ Smooth X ∧ density X = 𝔠 ∧
      D.PairwiseDisjoint (fun d ↦ closedBall d 1) ∧
      IsBallTiling ((fun d ↦ closedBall d 1) '' D) ∧
      ¬ FiniteDimensional ℝ X ∧ ¬ TopologicalSpace.SeparableSpace X ∧ ¬ CompleteSpace X
```

There is a rotund and smooth normed space of density $`\mathfrak c`$ with a tiling by pairwise disjoint closed balls of radius 1. The statement also records that this space is infinite-dimensional, not separable and not complete.

`continuum_le_density_of_disjoint_tiling` proves Klee's bound. If at least two pairwise disjoint closed convex sets with nonempty interior cover a normed space, its density is at least $`\mathfrak c`$. So the density in Corollary 2 is the smallest possible for a disjoint tiling.

`Stage.lemma3` gives the separating functional of a pair of centres with the bounds (i) to (iv) of Lemma 3. `Stage.lemma4` says that, on the vectors with coordinates in a finite set, finitely many penalties determine the set $`\{\Psi\le1\}`$.

## How the construction is represented

The written proof takes the union of an increasing sequence of spaces $`X_n`$. In Lean all norms live on one vector space: pairs of a vector of $`Y`$ and a finitely supported real function on the index set $`\mathbb N\times(Y\times\mathbb R)`$. The natural number in an index is the step at which the direction is added. The other part names the point to be covered, through a bijection of $`Y\times\mathbb R`$ with the whole vector space. The final norm of a vector is its norm at any late enough step.

The Lean construction differs from the written one in three ways.

- An index whose point is already covered, or does not belong to the space of its step, gets no centre. Its direction stays in the space as an additional unit vector. So the Lean space can be larger than the space of the written proof.
- The Lean set of pairs contains both orders of two new indices. The written proof chooses one order.
- The condition $`\Psi(z)\le1`$ for the infinite sum is stated as a bound for all finite partial sums.

For smoothness Lean uses one-sided estimates from convexity in place of the implicit function theorem.

## What is not covered

- The results from the literature that are quoted as background.
- The numerical check in `check.py`.

## Source files

- [Main theorems and the union of the steps](../../lean/Conjectures/RotundSmoothBallTilings.lean)
- [The induction step, Lemma 3 and Lemma 4](../../lean/Conjectures/RotundSmoothBallTilings/Step.lean)
- [The vector space, the indices and the norms before the penalties](../../lean/Conjectures/RotundSmoothBallTilings/Stage.lean)
- [Adding smooth convex penalties to a norm](../../lean/Conjectures/RotundSmoothBallTilings/Renorm.lean)
