# Lean formalization of Croft's rotation question

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3761) with Claude Opus 5.6.

Both written results of this folder are proved in Lean, without unproved hypotheses: the [counterexample in every dimension from three](PROOF.md) and the [positive result for hulls of balls centred on a line](BALLS-ON-A-LINE.md). The entry file is [CroftRotation.lean](../../lean/Conjectures/CroftRotation.lean).

## Definitions

The definitions are in [Defs.lean](../../lean/Conjectures/CroftRotation/Defs.lean).

- `Space d` is `EuclideanSpace ℝ (Fin d)`, and `SO d` is Mathlib's special orthogonal group of real matrices with its matrix topology. `act ρ` is multiplication by the matrix of the rotation.
- `copy S ρ w` is the set $`\rho(S)+w`$.
- `IsConvexBody K` says that `K` is compact and convex and has nonempty interior.
- `IsKakeya S K` says that for every rotation some translate of the rotated set lies in `K`.
- `CanRotate S K ρ₀ w₀ ρ₁ w₁` asks for continuous maps from the unit interval to `SO d` and to `Space d` that join the two copies, with the moving copy inside `K` at all times.
- `RotationProperty S` says that any two copies of `S` in `K` can be rotated into each other, for every convex body `K` with `IsKakeya S K`. For $`d\ge2`$ the condition that `K` has interior points is no restriction: `RotationProperty.canRotate_of_isCompact` gives the same conclusion for every compact convex `K`.

## The counterexample

**Lean excerpt**

```lean
theorem croft_counterexample (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ (e₁ : Space d) (S K : Set (Space d)),
      e₁ = EuclideanSpace.single ⟨0, by omega⟩ 1 ∧ IsConvexBody S ∧ IsConvexBody K ∧
      (∀ ρ : SO d, act ρ e₁ = e₁ → act ρ '' S = S) ∧
      Metric.closedBall 0 (1 - η) ⊆ S ∧ S ⊆ Metric.closedBall 0 (1 + η) ∧
      IsKakeya S K ∧
      (∀ (γ : unitInterval → SO d) (δ : unitInterval → Space d), Continuous γ → Continuous δ →
        act (γ 0) e₁ = e₁ → (∀ t, copy S (γ t) (δ t) ⊆ K) → ∀ t, act (γ t) e₁ = e₁) ∧
      (∃ w₀, copy S 1 w₀ ⊆ K) ∧ (∃ ρ w₁, act ρ e₁ ≠ e₁ ∧ copy S ρ w₁ ⊆ K) ∧
      (∀ w₀ ρ w₁, act ρ e₁ ≠ e₁ → ¬ CanRotate S K 1 w₀ ρ w₁)
```

This is the theorem of the written proof. For every $`d\ge3`$ and every $`\eta\gt0`$ there are a body of revolution `S`, between the balls of radius $`1-\eta`$ and $`1+\eta`$, and a convex body `K` that contains `S` in every orientation. A copy of `S` with axis direction $`e_1`$ keeps this direction during every continuous motion inside `K`. Copies with rotation `1` and copies with another axis direction exist in `K`, and none of the first kind can be rotated into one of the second kind.

`exists_not_rotationProperty` restates this as the failure of `RotationProperty S` and adds that `S` is not the hull of a compact family of balls with collinear centres. `rotationProperty_closedBall` records that balls have the property, so it is not stable under small perturbations.

The Lean proof uses the same wedges and alternating tilts as the written proof, with a simpler profile function. The profile is an infimum of explicit functions made of constants and parabolas, and `S` is defined as an intersection of half-spaces. Only upper bounds for its support function and the contact points in the wedge directions and in the direction $`-e_1`$ are needed, so no smoothness of the profile is used. The key inequality holds at every scale, without a compactness argument.

## Hulls of balls centred on a line

**Lean excerpt**

```lean
theorem rotationProperty_ballHull (hd : 2 ≤ d) {𝓑 : Set (Space d × ℝ)} (hB : IsCompact 𝓑)
    (hne : 𝓑.Nonempty) (hr : ∀ b ∈ 𝓑, 0 ≤ b.2) (hl : Collinear ℝ (Prod.fst '' 𝓑)) :
    RotationProperty (ballHull 𝓑)
```

Here `𝓑` is a nonempty compact set of pairs (centre, radius) with nonnegative radii and collinear centres, and `ballHull 𝓑` is the convex hull of the union of these closed balls. `isCompact_ballHull` shows that the hull is compact. The proof follows the written one. The measure step differs in one point: instead of polar coordinates and counting, it covers the exceptional set by countably many compact sets that every line in a suitable direction meets in a set of Hausdorff dimension at most one half.

Consequences, all for $`d\ge2`$:

- `rotationProperty_segment`: segments.
- `rotationProperty_two_balls`: the hull of any two balls, which includes sausages and cones over a ball.
- `rotationProperty_ellipsoid`: ellipsoids of revolution with semi-axis $`\alpha`$ along the axis and the other semi-axes $`\beta`$, where $`0\lt\beta\lt\alpha`$.
- `exists_rotationProperty`: a convex body that is neither a segment nor a ball and has the rotation property, as asked in Janzer's Question 5.2.

`ballHull_iff` proves the description in the closing remark of the written proof. Let `S` be a nonempty compact convex set in a real inner product space of finite dimension at least two, and let $`e`$ be a unit vector. Then `S` is the hull of a nonempty compact family of balls centred on $`\mathbb Re`$ if and only if its support function at unit vectors $`z`$ is a function of $`\langle z,e\rangle`$ that is convex on $`[-1,1]`$.

## Not covered

- Janzer's theorem that copies can always be rotated in the plane, and his counterexamples for $`d\ge4`$. They are cited in the remarks and not used in either proof.
- The one-line deduction of the sausage case from Janzer's theorem. The sausage case itself is covered.
- The numerical cross-check described in the review.

## Modules

- [Profile.lean](../../lean/Conjectures/CroftRotation/Profile.lean): the profile function and the key inequality.
- [Wedge.lean](../../lean/Conjectures/CroftRotation/Wedge.lean): the bodies `S` and `K`, the translates in every orientation, the barriers and the argument for continuous motions.
- [Counterexample.lean](../../lean/Conjectures/CroftRotation/Counterexample.lean): the first theorem.
- [Rotations.lean](../../lean/Conjectures/CroftRotation/Rotations.lean): lifting paths of unit vectors to paths of rotations, and paths in the stabilizer of a subspace.
- [Support.lean](../../lean/Conjectures/CroftRotation/Support.lean): free and critical axes, certificates and the estimates (1) to (6) of the written proof.
- [Glue.lean](../../lean/Conjectures/CroftRotation/Glue.lean) and [Lift.lean](../../lean/Conjectures/CroftRotation/Lift.lean): Lemma 1, lifting a transverse arc.
- [Generic.lean](../../lean/Conjectures/CroftRotation/Generic.lean): Lemma 2 and the path connectedness of the set of copies.
- [Balls.lean](../../lean/Conjectures/CroftRotation/Balls.lean) and [Examples.lean](../../lean/Conjectures/CroftRotation/Examples.lean): the second theorem, its examples and the description of the class.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
