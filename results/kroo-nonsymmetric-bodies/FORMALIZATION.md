# Lean formalization of the result on bodies that are not symmetric

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3731) with Claude Opus 5.6.

The module proves the three theorems and Proposition 4 of the [written proof](PROOF.md), the answers to Problems 7, 8 and 9 of Kroó's survey, and the remarks about quadrics, ellipsoids, triangles and half balls. It has no unproved hypotheses. All names below are in the namespace `KrooNonsymmetricBodies`.

Lean source: [main file](../../lean/Conjectures/KrooNonsymmetricBodies.lean), [definitions and gauge identities](../../lean/Conjectures/KrooNonsymmetricBodies/Basic.lean), [balls and ellipsoids](../../lean/Conjectures/KrooNonsymmetricBodies/Balls.lean), [limits opposite to a kink](../../lean/Conjectures/KrooNonsymmetricBodies/Corner.lean), [polytopes](../../lean/Conjectures/KrooNonsymmetricBodies/Polytopes.lean), [series of rational functions](../../lean/Conjectures/KrooNonsymmetricBodies/RationalSeries.lean), [smoothness](../../lean/Conjectures/KrooNonsymmetricBodies/Smooth.lean), [examples](../../lean/Conjectures/KrooNonsymmetricBodies/Examples.lean)

The argument uses two of Farzan Ahmed Hossain’s earlier formalizations, the [limit class on a compact set](https://github.com/1337isnot1337/solved-conjectures/pull/3714) and the [scaling identity for homogeneous polynomials](https://github.com/1337isnot1337/solved-conjectures/pull/3717). The proof for polytopes uses [finiteness of the extreme points of a polyhedron](https://github.com/1337isnot1337/solved-conjectures/blob/ceededce8dbcc240cc8bc32bfc0df2930b3c65a3/lean/Conjectures/CyrusianKaplanPolyhedronVertices.lean#L67) from [Cinna Davis’s work on ordinarization](https://github.com/1337isnot1337/solved-conjectures/pull/764).

## Definitions

**Lean excerpt**

```lean
def IsPairLimit (S : Set (Fin d → ℝ)) (N : ℕ → ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ h g : ℕ → MvPolynomial (Fin d) ℝ,
    (∀ k, (h k).IsHomogeneous (N k)) ∧ (∀ k, (g k).IsHomogeneous (N k + 1)) ∧
    TendstoUniformlyOn (fun k x ↦ MvPolynomial.eval x (h k) + MvPolynomial.eval x (g k)) f atTop S

def HasHomogeneousApproximation (S : Set (Fin d → ℝ)) : Prop :=
  ∀ f : (Fin d → ℝ) → ℝ, ContinuousOn f S → IsPairLimit S (fun n ↦ n) f
```

- `IsPairLimit S N f` says that $`f`$ is a uniform limit on $`S`$ of sums of homogeneous polynomials of degrees $`N_k`$ and $`N_k+1`$. Limits along an infinite set of degrees are the case $`N_k\to\infty`$. Only the values of $`f`$ on $`S`$ matter.
- `HasHomogeneousApproximation S` is the homogeneous approximation property of $`S`$. For a convex body it is applied to `frontier K`, the boundary.
- `unitBall a` is the closed Euclidean ball $`B(a,1)`$, written in coordinates. `ellipsoid T c` is $`\{x:\lVert T(x-c)\rVert\le1\}`$ for an invertible linear map $`T`$ and the Euclidean norm.
- A convex polytope is `convexHull ℝ s` for a finite set `s`. A face is an extreme subset, Mathlib's `IsExtreme`. This includes every exposed face. The convexity of a face is not needed. The dimension of a face is the dimension of the direction of its affine hull, `Module.finrank ℝ (vectorSpan ℝ F)`.
- `IsSmoothHypersurfaceNear S v` says that $`v\in S`$ and that, in an open neighbourhood of $`v`$, $`S`$ is the zero set of a $`C^\infty`$ function whose derivative vanishes nowhere on this neighbourhood.
- The gauge is Mathlib's `gauge K`. By `mem_frontier_iff_gauge` the boundary is the set where it equals $`1`$, and by `one_lt_gauge_iff` it is larger than $`1`$ exactly outside $`K`$.

## Balls

`unitBall_hasHomogeneousApproximation_iff` is Theorem 1, in every dimension.

**Lean excerpt**

```lean
theorem unitBall_hasHomogeneousApproximation_iff (a : EuclideanSpace ℝ (Fin d)) :
    HasHomogeneousApproximation (frontier (unitBall a)) ↔ ‖a‖ ≠ 1
```

`exists_pair_eq_of_totalDegree_le` is the step behind it. If $`L+Q=1`$ on a set $`S`$ with $`L\in H_1`$ and $`Q\in H_2`$, then every polynomial of degree at most $`n`$ agrees on $`S`$ with an element of $`H_n+H_{n+1}`$. This gives the remark about the error of approximation. `hasHomogeneousApproximation_of_quadric` is the property for every compact subset of such a quadric. `ellipsoid_hasHomogeneousApproximation_iff` says that the boundary of an ellipsoid has the property if and only if it does not contain the origin.

## Polytopes

`polytope_not_hasHomogeneousApproximation` and `polytope_not_isPairLimit_one` are the two parts of Theorem 2.

**Lean excerpt**

```lean
theorem polytope_not_isPairLimit_one {s : Set (Fin d → ℝ)} (hd : 2 ≤ d) (hs : s.Finite)
    (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s))
    (hsymm : -convexHull ℝ s ≠ convexHull ℝ s) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ¬ IsPairLimit (frontier (convexHull ℝ s)) N fun _ ↦ 1

theorem polytope_not_hasHomogeneousApproximation {s : Set (Fin d → ℝ)} (hd : 2 ≤ d)
    (hs : s.Finite) (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s))
    (hsymm : -convexHull ℝ s ≠ convexHull ℝ s) :
    ¬ HasHomogeneousApproximation (frontier (convexHull ℝ s))
```

`exists_common_zero` gives one boundary point at which all limits along all such sequences of degrees vanish.

`proposition_four` is Proposition 4.

**Lean excerpt**

```lean
theorem proposition_four {s : Set (Fin d → ℝ)} (hs : s.Finite)
    (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s)) {F : Set (Fin d → ℝ)}
    (hF : IsExtreme ℝ (convexHull ℝ s) F)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) + 2 = d) {v : Fin d → ℝ}
    (hvF : v ∈ intrinsicInterior ℝ F) (hv : -v ∉ convexHull ℝ s) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {f : (Fin d → ℝ) → ℝ}
    (hf : IsPairLimit (frontier (convexHull ℝ s)) N f) :
    f ((gauge (convexHull ℝ s) (-v))⁻¹ • -v) = 0
```

`limit_eq_zero_of_mem_face` is stronger. It holds for every point $`v`$ of a face of dimension at most $`d-2`$, not only for relative interior points, and in particular for vertices when $`d\ge2`$.

`triangle_not_hasHomogeneousApproximation` is the example of triangles in the plane with the origin in the interior.

## Smoothness

`isSmoothHypersurfaceNear` is Theorem 3.

**Lean excerpt**

```lean
theorem isSmoothHypersurfaceNear (hc : Convex ℝ K) (hK : IsCompact K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) (happrox : HasHomogeneousApproximation (frontier K))
    {v : Fin d → ℝ} (hv : v ∈ frontier K) (hv' : -v ∉ K) :
    IsSmoothHypersurfaceNear (frontier K) v
```

The proof uses only that the constant $`1`$ is a limit along all degrees. `exists_contDiffOn_gauge` states this version, with the conclusion that the gauge is $`C^\infty`$ on a ball around $`v`$.

`not_isPairLimit_one_of_corner` deduces that $`1`$ is not such a limit if $`K`$ has two different supporting hyperplanes at a point $`v\in K`$ with $`-v\notin K`$. `halfBall_not_isPairLimit_one` and `halfBall_not_hasHomogeneousApproximation` apply this to every half ball of radius one with the origin in its interior, for $`d\ge2`$.

## The three problems

`kroo_problem_seven` gives, for every $`d\ge1`$, a convex body that is not symmetric and has the property: a ball with $`\lvert a\rvert=2`$. `kroo_problem_eight` gives, for every $`d\ge2`$, a convex body with the origin in its interior that is not symmetric and does not have the property: the box $`[-1,2]^d`$. `kroo_problem_nine` says that every ball $`B(a,1)`$ with $`a\ne0`$ is not symmetric, and has the property if and only if $`\lvert a\rvert\ne1`$.

## Differences from the written proof

- The last step of Theorem 1 does not apply the Weierstrass theorem to $`f`$ directly. It uses the theorem of the [formalization for spheres with an irrational exponent](../kroo-l-alpha-spheres/README.md) that the limits on a compact set are the continuous functions that vanish at all common zeros of the limits. That theorem is proved in Lean from the Stone–Weierstrass theorem.
- In Section 3 the gauge of the polytope is written as the maximum of finitely many linear functionals, the extreme points of the polar body. The proof takes a line through $`v`$ on which the active functionals do not agree. It does not need that exactly two facets contain $`v`$.
- The proof of Theorem 2 applies the stronger form of Proposition 4 to the vertex itself. The written proof moves to a nearby point of a face of dimension $`d-2`$.
- In Section 4 the derivatives of all orders are not estimated at once. The Lean proof shows that the partial derivatives of the terms $`W_n/(h_nh')`$ are again quotients that satisfy the same kind of bounds on a smaller ball, with a larger $`\rho\lt1`$, and uses induction on the order.

## Scope

All numbered statements of the written proof are covered. `exists_halfBall_not_isSmoothHypersurfaceNear` states that the boundary of a half ball with the origin in its interior is not a smooth hypersurface near some boundary point $`v`$ with $`-v`$ outside the half ball. As in the written result, it is not decided which smooth bodies without symmetry, other than ellipsoids, have the property.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
