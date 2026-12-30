# No point-finite cover of an infinite-dimensional Hilbert space by closed balls of positive radius

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3897) with Claude Opus 5.6. Claude wrote the mathematical proof with Cinna Davis.

The written theorem is completely proved in Lean 4 with Mathlib. The main file is [`PointFiniteHilbertBalls.lean`](../../lean/Conjectures/PointFiniteHilbertBalls.lean). The proof uses no hypothesis from the literature and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main theorem

**Lean excerpt**

```lean
structure IsPointFiniteBallCovering {X : Type*} [PseudoMetricSpace X] (𝓑 : Set (Set X)) : Prop where
  isBall : ∀ B ∈ 𝓑, ∃ (c : X) (ρ : ℝ), 0 < ρ ∧ B = closedBall c ρ
  cover : ⋃₀ 𝓑 = univ
  pointFinite : ∀ x, {B ∈ 𝓑 | x ∈ B}.Finite

variable (𝕜 : Type*) [RCLike 𝕜]

theorem no_pointFinite_closedBall_covering {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (hH : ¬ FiniteDimensional 𝕜 H) :
    ¬ ∃ 𝓑 : Set (Set H), IsPointFiniteBallCovering 𝓑
```

This is Theorem 1 of the proof for every real or complex Hilbert space of infinite dimension. The space may have any density and may live in any universe. A covering is a set of subsets of the space, so equal balls count once.

The main file also proves three variants and a remark:

- `no_pointFinite_closedBall_family` treats indexed families, in which balls may repeat. If such a family of closed balls of positive radius covers the space, then some point lies in infinitely many members.
- `no_pointFinite_closedBall_covering_l2` is the case of real or complex $`\ell_2(\Gamma)`$ for every infinite index set $`\Gamma`$.
- `no_pointFinite_closedBall_covering_l2_continuum` is the case of real $`\ell_2(\mathbb R)`$. The index set has cardinality $`\mathfrak c`$, so this answers Problem 6.3 of De Bernardi, Russo and Somaglia.
- `singletons_pointFinite` shows that the single points form a point-finite covering by closed balls of radius $`0`$ (Remark 3).

Two further theorems are not part of the written result. `exists_pointFinite_closedBall_covering_of_finiteDimensional` covers every finite-dimensional real or complex normed space by closed balls of radius 1 so that the covering is point-finite. So `exists_pointFinite_closedBall_covering_iff` holds: a real or complex Hilbert space has a point-finite covering by closed balls of positive radius if and only if its dimension is finite.

## Where each step is proved

| Written step | Lean theorem | File |
| --- | --- | --- |
| Lemma 2 | `slices_miss_sphere` | [`Slices.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/Slices.lean) |
| Lemma 3 | `balls_miss_sphere`, `power_pos` | [`Spheres.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/Spheres.lean) |
| Section 3 | `uncovered_nonempty`, `exists_large_radius_region` | [`GoodPairs.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/GoodPairs.lean) |
| Section 4, good pairs and formula (6) | `exists_good`, `Good.sphereData` | [`GoodPairs.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/GoodPairs.lean) |
| Lemma 4 | `subset_ballsAt`, `good_transfer`, `good_contact` | [`GoodPairs.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/GoodPairs.lean) |
| Lemma 5 | `exists_final_good` | [`GoodPairs.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/GoodPairs.lean) |
| Formula (9) | `SphereData.exists_point` | [`Touching.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/Touching.lean) |
| Lemma 6 | `touch_only` | [`Touching.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/Touching.lean) |
| Lemma 7 | `finite_large_balls` | [`Touching.lean`](../../lean/Conjectures/PointFiniteHilbertBalls/Touching.lean) |
| Statement (10) | `exists_small_ball_region` | [main file](../../lean/Conjectures/PointFiniteHilbertBalls.lean) |
| Section 7 | `not_covering_of_pairs` | [main file](../../lean/Conjectures/PointFiniteHilbertBalls.lean) |

In these steps the space is real and a ball is given by the pair of its centre and radius. The set `uncovered 𝓑` is $`S`$, the set `ballsAt 𝓑 x` is $`\mathcal D(x)`$, and `commonBoundary 𝓓` is $`E_{\mathcal D}`$. Complex spaces are reduced to real ones at the end.

## Differences from the written proof

- Lemma 2 uses no gauge. The closed pieces of the facet are written as intersections of half-spaces. The functionals may be zero.
- Lemma 4(b) uses one auxiliary direction and needs no case distinction on the span.
- Lemma 7 covers a bounded part of a finite-dimensional space by finitely many small balls. The written proof passes to convergent subsequences.

Baire's theorem, the uniform boundedness principle and the Banach–Alaoglu theorem come from Mathlib. The facts that closed convex sets are weakly closed and that weak compactness passes to closed convex subsets come from [`DisjointConvexTilings/Basic.lean`](../../lean/Conjectures/DisjointConvexTilings/Basic.lean).

## Not covered

The nonexistence theorem concerns closed balls of the Hilbert norm. The singleton example works in every metric space, and the positive-radius construction works in every finite-dimensional real or complex normed space. The proof does not address $`\ell_p(\Gamma)`$ with $`p\ne2`$ or about coverings that use both open and closed balls. The earlier theorems that the landing page and the source list cite are not formalized, and the proof does not use them. Klee's 1986 covering is not constructed in Lean either. That it is not point-finite for $`p=2`$ follows from the main theorem.
