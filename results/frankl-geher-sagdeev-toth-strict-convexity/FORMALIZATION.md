# Lean formalization of the strictly convex coloring counterexample

Lean verifies the full theorem of [PROOF.md](PROOF.md). There are a strictly convex norm on real five-space and a fixed bounded countably infinite set such that every coloring of the space with colors in $`\mathbb N`$ has an isometric copy of the set that misses a color. The proof has no unproved hypothesis: it constructs the norm and proves every support estimate.

[Lean source](../../lean/Conjectures/FranklGeherSagdeevTothStrictConvexity.lean) · [Written proof](PROOF.md) · [Question after Theorem 2.1 of the source paper](https://doi.org/10.1007/s00454-024-00702-5)

## Main theorems

`FranklGeherSagdeevTothStrictConvexity.strict_convex_counterexample` is the elementary form.

**Lean excerpt**

```lean
abbrev Point := Fin 5 → ℝ

def StrictNorm (N : Point → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
  (∀ (a : ℝ) x, N (a • x) = |a| * N x) ∧
  (∀ x y, N (x + y) ≤ N x + N y) ∧
  (∀ x y, x ≠ y → N x = 1 → N y = 1 → N ((1 / 2 : ℝ) • (x + y)) < 1)

theorem strict_convex_counterexample :
    ∃ (norm : Point → ℝ) (x : ℕ → Point),
      StrictNorm norm ∧ Function.Injective x ∧ (∃ R : ℝ, ∀ i, norm (x i) ≤ R) ∧
      ∀ c : Point → ℕ, ∃ (y : ℕ → Point) (k : ℕ),
        (∀ i j, norm (y i - y j) = norm (x i - x j)) ∧ (∀ i, c (y i) ≠ k)
```

The norm and the sequence are chosen before the coloring. The coloring is an arbitrary function, with no measurability or other condition. The map from `x i` to `y i` preserves all pairwise distances; it need not extend to an isometry of the space.

`FranklGeherSagdeevTothStrictConvexity.strictConvexSpace_counterexample` states the same result with Mathlib's structures.

**Lean excerpt**

```lean
theorem strictConvexSpace_counterexample :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      StrictConvexSpace ℝ E ∧ Module.finrank ℝ E = 5 ∧
      ∃ M : Set E, M.Infinite ∧ M.Countable ∧ Bornology.IsBounded M ∧
        ∀ c : E → ℕ, ∃ f : M → E, Isometry f ∧ ∃ k, ∀ x, c (f x) ≠ k
```

## How the construction is modeled

The formal proof keeps the overall construction of the written proof: quadratic arcs, a secondary copy for each arc, and the coloring argument. It changes the constants, the direction vectors of the arcs and the way the norm is assembled, so that every choice is explicit.

- The parameters are $`t_i=100^{-(i+1)}`$ for $`i\ge0`$. The arc for $`t`$ is `arc t α`, the point with coordinates $`(t-2t\alpha^2,\ t^2,\ \alpha^2,\ \alpha(1-t^2/2),\ \alpha t)`$ for $`0\le\alpha\le t^3`$. The written proof uses the normalized directions $`a_i=(e_1+t_ie_2)/\sqrt{1+t_i^2}`$ and $`b_i=(c-2t_ia)/\sqrt{1+4t_i^2}`$. Lean uses the rational directions $`(1-t_i^2/2)e_1+t_ie_2`$ and $`c-2t_ia`$ instead, which are not unit vectors. The explicit width $`t^3`$ replaces the compactness choice of $`\lambda_i`$.
- The common distance is `r i k`, equal to $`\lvert t_i-t_k\rvert\,(1+(t_i+t_k)^2/2)`$. This rational expression replaces the Euclidean length in the written proof.
- The secondary copy for the arc $`j`$ consists of the points `arc (t j) (t i)`.
- `primFun` and `secFun` are explicit supporting functionals. For two primary vectors with the same first index, `prim_identity` gives the exact support gap multiplied by a positive factor. `prim_gap` turns it into a uniform estimate, and `prim_variation` bounds the tangent error of the $`\ell^4`$ norm. For two secondary vectors, `sec_identity` gives the exact gap and `sec_gap` the estimate. These identities replace the Hessian bounds.
- The remaining pairs are bounded directly from coordinate estimates: `prim_cross` treats primary vectors with different first indices, and `prim_sec` and `sec_prim` treat a primary and a secondary vector in either order.
- `exists_strictNorm` replaces the gauge of a convex body. The norm is $`10^{-6}`$ times the $`\ell^4`$ norm plus the supremum of $`\lvert L\rvert`$ over a bounded family of linear functionals $`L`$. This is a strictly convex norm because the $`\ell^4`$ norm is one, and the support gaps absorb the tangent error of the $`\ell^4`$ norm.
- `exists_arc_norm` records the outcome: one strictly convex norm gives the distance `r i k` for every independent selection from the arcs and for every secondary copy.

## Scope

The module covers the theorem of [PROOF.md](PROOF.md) in dimension five, in both forms above. It does not cover the coloring theorem for strictly convex planes in [FINITE-SPHERES.md](FINITE-SPHERES.md) or the results in [POLYNOMIAL-NORMS.md](POLYNOMIAL-NORMS.md). It also does not address the separate two-color question or dimensions three and four.

The two main theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
