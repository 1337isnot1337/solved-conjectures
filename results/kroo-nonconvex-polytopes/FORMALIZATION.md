# Lean formalization of the result on polytopes that are not convex

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3717) with Claude Opus 5.6.

The module proves both theorems and both lemmas of the [written proof](PROOF.md), and the two remarks about reentrant points, without unproved hypotheses. All names below are in the namespace `KrooNonconvexPolytopes`.

Lean source: [main file](../../lean/Conjectures/KrooNonconvexPolytopes.lean), [definitions and gauge](../../lean/Conjectures/KrooNonconvexPolytopes/Basic.lean), [Lemma 4](../../lean/Conjectures/KrooNonconvexPolytopes/Jensen.lean), [Theorem 2](../../lean/Conjectures/KrooNonconvexPolytopes/Reentrant.lean), [the box with a dent](../../lean/Conjectures/KrooNonconvexPolytopes/Dent.lean), [Lemma 3 and Theorem 1](../../lean/Conjectures/KrooNonconvexPolytopes/Example.lean), [existence of reentrant points](../../lean/Conjectures/KrooNonconvexPolytopes/Existence.lean)

## Theorems

`exists_innerFacet_point_notMem_zeroSet` is Theorem 1. For every $`d\ge2`$ there is a star-like polytope $`K=-K`$ in $`\mathbb R^d`$ that is not convex and has a facet in the interior of its convex hull with a relative interior point outside $`Z(K)`$.

**Lean excerpt**

```lean
theorem exists_innerFacet_point_notMem_zeroSet (d : ℕ) (hd : 2 ≤ d) :
    ∃ K F : Set (Fin d → ℝ), IsStarLike K ∧ IsPolytope K ∧ ¬ Convex ℝ K ∧ IsInteriorFacet K F ∧
      ∃ x ∈ intrinsicInterior ℝ F, x ∉ zeroSet K
```

`kroo_problem_six` is the negative answer to Problem 6 in every dimension $`d\ge2`$: it is not true that $`Z(K)`$ is the union of the inner facets for every star-like polytope $`K=-K`$ that is not convex. By `not_forall_sUnion_innerFacet_subset` this union is not even contained in $`Z(K)`$ in general. Here an inner facet is any facet that is not contained in the boundary of the convex hull, as in the source.

`zeroSet_mem_nhdsWithin` is Theorem 2. Let $`K=-K`$ be star-like, and let $`v`$ be a boundary point near which the gauge of $`K`$ is $`\min(l_1,l_2)`$ for two different linear functionals with $`l_1(v)=l_2(v)=1`$. Then $`Z(K)`$ contains a neighbourhood of $`v`$ in $`\partial K`$.

**Lean excerpt**

```lean
theorem zeroSet_mem_nhdsWithin {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K)
    {v : Fin d → ℝ} (hv : v ∈ frontier K) (l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ) (hne : l₁ ≠ l₂)
    (h1 : l₁ v = 1) (h2 : l₂ v = 1) (hp : ∀ᶠ x in 𝓝 v, gauge K x = min (l₁ x) (l₂ x)) :
    zeroSet K ∈ 𝓝[frontier K] v
```

The written theorem assumes that $`K`$ is a polytope. The Lean theorem does not need this.

`subseqZeroSet_mem_nhdsWithin` is the same statement for the larger class of limits along any sequence of degrees that tends to infinity. The zero set of that class is contained in $`Z(K)`$, so this statement is stronger. `exponential_decay` is the estimate behind both: there are $`s\gt0`$ and a neighbourhood of $`v`$ in $`\partial K`$ on which every homogeneous polynomial of degree $`N`$ with $`\lvert h\rvert\le C`$ on $`\partial K`$ satisfies $`\lvert h\rvert\le Ce^{-sN}`$. Here $`s`$ and the neighbourhood do not depend on $`N`$, $`h`$ or $`C`$.

`quad_zero_lt_one` is Lemma 3, for the boundary of the box with a dent.

`log_abs_eval_zero_le` and `mean_log_eq_integral` are the inequality and the equality in Lemma 4, for a real polynomial $`P`$ and $`s\gt0`$. The equality holds for every $`P\ne0`$. The inequality has the hypothesis $`P(0)\ne0`$, because Lean defines $`\log 0`$ as $`0`$; in the written lemma the left side is then $`-\infty`$.

`exists_reentrant_point` shows that points as in Theorem 2 exist on every star-like polytope $`K=-K`$ that is not convex.

**Lean excerpt**

```lean
theorem exists_reentrant_point {K : Set (Fin d → ℝ)} (hK : IsStarLike K) (hP : IsPolytope K)
    (hconv : ¬ Convex ℝ K) :
    ∃ v ∈ frontier K, ∃ l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ, l₁ ≠ l₂ ∧ l₁ v = 1 ∧ l₂ v = 1 ∧
      ∀ᶠ x in 𝓝 v, gauge K x = min (l₁ x) (l₂ x)
```

`zeroSet_not_subset_codim_two` deduces that for such $`K`$ the set $`Z(K)`$ is not contained in any finite union of affine subspaces of dimension at most $`d-2`$. So it is not the union of the inner faces of dimension $`d-2`$.

`planar_example` is the last remark of the written proof. In the plane the points $`(1,1)`$ and $`(1,-1)`$ satisfy the hypothesis of Theorem 2 and lie on the inner facet $`\{1\}\times[-1,1]`$, and this facet is not contained in $`Z(K)`$.

## Definitions

- `IsStarLike K` says that $`K`$ is compact, $`K=-K`$, and $`tx`$ is an interior point of $`K`$ for $`x\in K`$ and $`0\le t\lt1`$.
- `IsPolytope K` says that $`K`$ is bounded and a finite union of finite intersections of closed half-spaces. By the theorem of Minkowski and Weyl these are the finite unions of convex hulls of finite sets. This equivalence is not used or proved in Lean.
- `IsFacet K F` says that $`F`$ is the closure of a connected component of the flat part of $`\partial K`$ in some hyperplane. The flat part (`flatPart`) consists of the points of the hyperplane that have a neighbourhood in the hyperplane contained in $`\partial K`$.
- `IsInnerFacet K F` says in addition that $`F`$ is not contained in the boundary of the convex hull of $`K`$. This is the notion of the source, and such a facet may touch that boundary. `IsInteriorFacet K F` is stronger and says that $`F`$ lies in the interior of the convex hull.
- `limitFunctions K` is the class $`\mathcal A(K)`$: functions $`f`$ for which there are homogeneous polynomials $`h_n`$ of degree $`n`$ and $`g_n`$ of degree $`n+1`$, for every $`n`$, such that $`h_n+g_n\to f`$ uniformly on $`\partial K`$. Only the values of $`f`$ on $`\partial K`$ matter.
- `zeroSet K` is $`Z(K)`$, the set of boundary points at which every function in this class vanishes.
- The gauge is Mathlib's `gauge K`. `IsStarLike.isLeast_gauge` shows that it is $`\min\{t\ge0:x\in tK\}`$, `IsStarLike.continuous_gauge` that it is continuous, and `IsStarLike.mem_frontier_iff` that $`\partial K`$ is the set where it equals $`1`$.

Homogeneous polynomials are Mathlib's `MvPolynomial (Fin d) ℝ` with `IsHomogeneous`. The relative interior is Mathlib's `intrinsicInterior`.

## Differences from the written proof

- In Theorem 1 the approximation is shown on the whole facets $`x_1=\pm1`$, and an explicit bound for the quadratic forms on the part of $`K`$ with $`\lVert x'\rVert\ge1`$ replaces the compactness argument.
- In Theorem 2 the integral in Lemma 4 is estimated in the variable $`\theta`$, with other constants.
- The written argument for the existence of reentrant points shows that the gauge would otherwise be convex along every line that avoids the cones of codimension two. The Lean proof takes a generic segment on which the gauge is not convex and finds the point directly, at the first maximum of the difference between the gauge and its chord.

## Scope

The facts that the written text cites from Kroó are not formalized, and no Lean theorem depends on them: that $`\mathcal A(K)`$ consists of all continuous functions that vanish on $`Z(K)`$, that $`Z(K)`$ contains the inner faces of dimension $`d-2`$, and that it is contained in the union of the inner facets. The list of the eight vertices of the octagon is not a Lean statement either; the planar set is given by its inequalities. As in the written result, $`Z(K)`$ is not determined for a general polytope.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
