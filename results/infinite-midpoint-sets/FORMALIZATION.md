# Lean formalization of the infinite midpoint set theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3754) with Claude Opus 5.6.

Theorem 1 and Proposition 2 of the [written proof](PROOF.md) are proved in Lean 4 without assuming any published theorem. The statements are in the [main module](../../lean/Conjectures/InfiniteMidpointSets.lean) and in [the module on positively curved spheres](../../lean/Conjectures/InfiniteMidpointSets/Finite.lean).

## Definitions

- `IsMSet S` says that every vector in $`S`$ has norm greater than $`1`$, and that the midpoint of any two distinct vectors in $`S`$ has norm $`1`$.
- `IsSmoothSpace X` says that the norm of $`X`$ is differentiable at every nonzero vector.
- Strict convexity is Mathlib's `StrictConvexSpace ℝ X`.
- `HasPositivelyCurvedSphere X` says that the unit sphere is a hypersurface of class $`C^2`$ with positive definite second fundamental form. Near every unit vector $`x`$ the sphere is the zero set of a function $`g`$ that is $`C^2`$ at $`x`$ and has nonzero derivative there. The second derivative of $`g`$ at $`x`$ is positive definite on the kernel of the first derivative, which is the tangent space. Replacing $`g`$ by $`-g`$ is allowed, so the choice of the normal direction does not matter.

## Theorems

`exists_smooth_strictConvex_infinite_isMSet` is Theorem 1. For every $`d\ge4`$ there is a real normed space of dimension $`d`$ that is smooth and strictly convex and has an infinite M-set.

**Lean excerpt**

```lean
theorem exists_smooth_strictConvex_infinite_isMSet (d : ℕ) (hd : 4 ≤ d) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      finrank ℝ X = d ∧ IsSmoothSpace X ∧ StrictConvexSpace ℝ X ∧
        ∃ S : Set X, S.Infinite ∧ IsMSet S
```

`swanepoel_conjecture_one` is the case $`d=4`$, which is Conjecture 1 of Swanepoel (2011).

`IsMSet.finite` is Proposition 2.

**Lean excerpt**

```lean
theorem IsMSet.finite [FiniteDimensional ℝ X] (hX : HasPositivelyCurvedSphere X) {S : Set X}
    (hS : IsMSet S) : S.Finite
```

`hasPositivelyCurvedSphere_of_innerProductSpace` checks the hypothesis of Proposition 2 for every real inner product space.

`IsMSet.encard_le_three` proves the remark on $`d=1`$: in a one-dimensional real normed space every M-set has at most $`3`$ points. `IsMSet.encard_le_two` improves this to $`2`$ points, and `isMSet_real_pair` shows that $`2`$ is attained.

`exists_smooth_strictConvex_not_positivelyCurved` combines Theorem 1 and Proposition 2: for every $`d\ge4`$ there is a smooth and strictly convex space of dimension $`d`$ whose unit sphere is not positively curved in this sense.

## Differences from the written proof

- The written proof quotes a convex extension theorem of Azagra and Mudarra. The Lean proof does not use it. It constructs the norm directly from the compact family of points and functionals, in [the module on smooth norms](../../lean/Conjectures/InfiniteMidpointSets/SmoothNorm.lean). One part of the norm is the support function of a strictly convex compact set, which is differentiable away from $`0`$ because its maximizers are unique. A small multiple of the squared Euclidean norm is added to its square, and this makes the norm strictly convex.
- The [points and functionals](../../lean/Conjectures/InfiniteMidpointSets/Points.lean) are those of the written proof, up to an index shift, the signs of two coordinates and a rescaling of the functionals. The sets $`I`$ with at most two elements are pairs in a compact subspace of $`\mathbb N_\infty\times\mathbb N_\infty`$, where $`\mathbb N_\infty`$ is the set of natural numbers with a point at infinity.
- All dimensions $`d\ge4`$ are treated at once, with the points in a four-dimensional subspace.
- The proof of Proposition 2 uses the defining function $`g`$ instead of a graph. It replaces the Gram matrix by a limit direction in the tangent space on which the second derivative would vanish.

## Not covered

The written proof cites Swanepoel's theorems that an M-set in a strictly convex space has at most $`3`$ points in dimension $`2`$ and at most $`4`$ points in dimension $`3`$. They are not formalized and not assumed. So the remark that $`d\ge4`$ is necessary is proved in Lean only for $`d=1`$. The extension theorem of Azagra and Mudarra is not formalized either.

## Checks

The modules contain no `sorry` and no custom axiom. The theorems named above depend only on `propext`, `Classical.choice` and `Quot.sound`.
