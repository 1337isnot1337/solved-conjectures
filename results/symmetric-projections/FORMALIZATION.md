# Lean formalization of the theorem on symmetric projections

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3917) with Claude Sonnet 5.6. Claude wrote the proof for Cinna Davis’s project.

Theorem 1 of the [written proof](PROOF.md), the counterexample for planar projections and Remarks 2 and 3 at the end of the proof are formalized in Lean 4 with Mathlib. For Remark 1, Lean proves the planar counterexample. The proofs use no `sorry` and no unproved hypothesis. The results of the literature that the written proof cites are proved in Lean, taken from Mathlib or replaced by other arguments.

The statements are in [SymmetricProjections.lean](../../lean/Conjectures/SymmetricProjections.lean). The proof is in the files of the folder `lean/Conjectures/SymmetricProjections/`. All names below are in the namespace `SymmetricProjections`.

## Definitions

The definitions are in [Complete.lean](../../lean/Conjectures/SymmetricProjections/Complete.lean) and [Body.lean](../../lean/Conjectures/SymmetricProjections/Body.lean).

- A convex body is Mathlib’s `ConvexBody`, a nonempty compact convex set. The interior may be empty, so nonempty interior is a separate hypothesis where it matters. The space is `EuclideanSpace ℝ (Fin n)`.
- `proj P K` is the orthogonal projection of $`K`$ to the subspace $`P`$, as a subset of $`P`$.
- `IsEllipsoid S` says that $`S`$ is the image of the closed unit ball under an invertible linear map. These are the ellipsoids centred at the origin.
- `Complete G`, for a subgroup $`G`$ of the group of linear isometries of $`P`$, says that every centred ellipsoid that is invariant under $`G`$ is a ball centred at the origin.
- `CompleteSymmetry L` says that there is a complete group $`G`$ such that for every $`\varphi\in G`$ some translate of $`\varphi(L)`$ is $`L`$. The translation may depend on $`\varphi`$, and the group may depend on the subspace.
- `CompletelySymmetric L` says that a complete group maps $`L`$ to itself. The lemma `CompletelySymmetric.completeSymmetry` shows that a translate of a completely symmetric set has a complete symmetry.
- `supp K` is the support function of $`K`$.

## Theorems

- `theorem_1` is Theorem 1. Let $`3\le j\lt n`$ and let $`K`$ be a convex body in $`\mathbb R^n`$. If the projection of $`K`$ to every subspace of dimension $`j`$ has a complete symmetry, then $`K`$ is a closed ball of some radius $`r\ge0`$. The version `body_ball` holds in every finite-dimensional real inner product space.
- `theorem_1_iff` adds the converse: for $`3\le j\lt n`$ a convex body is a closed ball, of radius at least 0, exactly if all its $`j`$-dimensional projections have a complete symmetry.
- `theorem_1_of_interior` adds that the radius is positive if $`K`$ has nonempty interior.
- `planar_counterexample` is the example for $`j=2`$. For every $`n\ge3`$ and $`0\lt\varepsilon\le1/12`$ there is a convex body with nonempty interior whose support function on the unit sphere is $`1+\varepsilon x_1x_2x_3`$. It is not a ball, and each of its projections to planes is a translate of a completely symmetric set. The Lean statement numbers the coordinates from 0.
- `question_1_1` answers Question 1.1. Fix $`2\le j\lt n`$. Suppose that a convex body in $`\mathbb R^n`$ has nonempty interior and that every $`j`$-dimensional projection has a complete symmetry. These hypotheses force the body to be a ball exactly when $`j\ge3`$. The translation may depend on the group element.
- `question_4_6` proves Remark 2. Here $`n\ge3`$ and the convex body has nonempty interior. Each projection of dimension 2 through $`n-1`$ must be a translate of a completely symmetric set. This condition forces the body to be a ball exactly when $`n\ge4`$.
- `odd_linear` is Remark 3, for a space $`E`$ of dimension at least 4. The odd function on the sphere is represented by its extension $`g`$ with $`g(tx)=t\,g(x)`$ for all real $`t`$. The condition of class $`C^{1,1}`$ is stated for the extension: $`g`$ is differentiable away from the origin, and its derivative is Lipschitz on the unit sphere. If for every unit vector $`u`$ the restriction of $`g`$ to $`u^\perp`$ is the sum of a linear function and a function that is invariant under an irreducible group, then $`g`$ is linear.
- `complete_iff` says that a group of linear isometries of a nonzero space is complete if and only if it is irreducible over the reals.

**Lean excerpt**

```lean
theorem theorem_1 {n j : ℕ} (hj : 3 ≤ j) (hjn : j < n) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h : ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = j →
      CompleteSymmetry (proj P (K : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ (b : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall b r
```

## The proof

The formal proof has the structure of the written proof, with these correspondences and changes.

- **Integrals.** Integrals over an equator $`S\cap u^\perp`$ are replaced by integrals over the unit ball of the whole space of functions composed with the orthogonal projection to $`u^\perp`$. So no measure on the equators is needed.
- **Cited theorems.** `radon_injective` is the injectivity of the spherical Radon transform on even continuous functions. `even_constant` is Theorem 1.9 of the 2016 paper for continuous functions, which is the case used here. The theorem is stated in the paper for bounded functions. Both are proved in [Radon.lean](../../lean/Conjectures/SymmetricProjections/Radon.lean). Rademacher’s theorem is taken from Mathlib.
- **Lemmas 1 to 3.** The derivative of the centroid map and the derivative along a great circle are in [Calculus.lean](../../lean/Conjectures/SymmetricProjections/Calculus.lean) and [Flow.lean](../../lean/Conjectures/SymmetricProjections/Flow.lean). The conclusion that $`g`$ is linear is `Data.linear` in [Core.lean](../../lean/Conjectures/SymmetricProjections/Core.lean).
- **Lemma 5 and Proposition 6.** `Data.const_scalar` in [ConstMax.lean](../../lean/Conjectures/SymmetricProjections/ConstMax.lean) is Proposition 6. It compares the largest eigenvalue with the other eigenvalues, so it does not need the joint eigenspaces of Lemma 5.
- **Lemmas 4 and 7.** The maximum $`E(u)`$ is compared with a smooth function that touches it from above, so its points of differentiability are not used. The theorem of Montgomery and Zippin is not used. At a touching point where the derivative is not zero the symmetry group is finite, and `Data.gam_near` in [Groups.lean](../../lean/Conjectures/SymmetricProjections/Groups.lean) shows directly that nearby groups of the same order are close to it. The first-order equation is `Data.first_order` in [Variation.lean](../../lean/Conjectures/SymmetricProjections/Variation.lean).
- **Proposition 8.** `exists_simplex` is Step 1, `Data.exists_forms` is the smoothing in Step 2, `Simplex.exists_pairs` is Step 3, and `simplex_false` contains the contradiction of Steps 4 and 5.
- **Reductions.** `Supp.ball` in [Support.lean](../../lean/Conjectures/SymmetricProjections/Support.lean) is the case of hyperplanes. `body_ball` applies it to all subspaces of dimension $`j+1`$.

So the lemmas of the written proof are not all present in their exact form. Every theorem stated in the note is.

## Not covered

- The sentences of the [landing page](README.md) about examples of completely symmetric sets, such as cubes, simplices and the rotations of a regular tetrahedron.
- The results of the source papers that the note only quotes, such as the theorem on $`q`$-fold symmetry with $`q\ge4`$.
- In Remark 1, the assertion that $`\nabla E`$ is nonzero at some point $`u`$ and that the associated simplex is an equilateral triangle. The [planar proof](../../lean/Conjectures/SymmetricProjections/Planar.lean) constructs the rotation through 120 degrees directly.
- The numerical [checker](check.py), which is not part of the proof.

## Verification

From the folder `lean` run `lake build Conjectures.SymmetricProjections`. Every theorem in the list above depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
