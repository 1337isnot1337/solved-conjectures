# Lean formalization

The results of [PROOF.md](PROOF.md), and the two counterexamples to Theorem 6 as printed that are described in [REVIEW.md](REVIEW.md), are proved in Lean. The main file is [ConwayCroftAngles.lean](../../lean/Conjectures/ConwayCroftAngles.lean), with namespace `ConwayCroftAngles`.

## Model

A point set is a finite subset of the Euclidean plane, `EuclideanSpace ℝ (Fin 2)`, with no three distinct points collinear (`noThreeCollinear`). Angles are Mathlib's unoriented angles in radians. `angleCount P p` is the number of ordered triples of distinct points whose angle at the middle point satisfies `p`, divided by two, so each vertex and unordered pair counts once. `IsLimitOfMinima p L` says that for every $`n\ge3`$ the least count over $`n`$ points is attained, and that this minimum divided by $`3\binom n3`$ tends to $`L`$.

`F α` and `G α` are these limits for angles strictly greater than $`\alpha`$ and strictly less than $`\alpha`$. `isLimitOfMinima_limFrac` proves that the limit exists for every predicate, and `limit_unique` that any number satisfying `IsLimitOfMinima` equals it.

The definitions and the statement `two_orders` agree with the formalization goal `Prove2MePlanarAngleTails.two_orders`, which follows from `ConwayCroftAngles.two_orders` by `exact`.

## Statements

In the first three rows $`0\lt\varepsilon\lt\pi/3`$, $`k=\lceil\pi/\varepsilon\rceil`$, $`s=k-1`$ and $`M=2^k`$.

| Lean theorem | Statement |
|---|---|
| `explicit_bounds` | $`1/(3\binom M2)\le F(\pi-\varepsilon)\le\frac{16}{3}4^{-k}`$ and $`\frac1{2k}+\frac k6\sin^2\frac{\pi}{2k}\le G(\varepsilon)\le\frac1s-\frac1{3s^2}`$ |
| `two_sided` | $`\frac16 4^{-\pi/\varepsilon}\le F(\pi-\varepsilon)\le\frac{16}{3}4^{-\pi/\varepsilon}`$ and $`\varepsilon/(2\pi)\le G(\varepsilon)\le3\varepsilon/(2\pi)`$ |
| `two_orders` | the limits exist for every $`\alpha`$ in $`(0,\pi)`$, and common positive constants give both orders |
| `log_F_limit` | $`\varepsilon\log F(\pi-\varepsilon)\to-\pi\log4`$ as $`\varepsilon\downarrow0`$ |
| `G_constants` | for every $`\delta\gt0`$, $`\frac12+\frac{\pi^2}{24}-\delta\le\pi G(\varepsilon)/\varepsilon\le1+\delta`$ for all small enough $`\varepsilon\gt0`$ |
| `theorem6_points` | for every integer $`h\ge2`$ there are $`2^{2h}`$ points with no three collinear and no angle above $`\pi-1/h`$ |
| `theorem6_limit` | for every integer $`h\ge2`$, $`F(\pi-1/h)\le1/(3\cdot16^h)\lt2/8^h`$ |

**Lean excerpt**

```lean
theorem two_orders :
    ∃ F G : ℝ → ℝ,
      (∀ α : ℝ, 0 < α → α < Real.pi →
        IsLimitOfMinima (fun θ => α < θ) (F α) ∧
        IsLimitOfMinima (fun θ => θ < α) (G α)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ ε : ℝ, 0 < ε → ε < Real.pi / 3 →
          c * Real.rpow 4 (-(Real.pi / ε)) ≤ F (Real.pi - ε) ∧
          F (Real.pi - ε) ≤ C * Real.rpow 4 (-(Real.pi / ε)) ∧
          c * ε ≤ G ε ∧ G ε ≤ C * ε
```

## Files

| File | Contents |
|---|---|
| [Basic.lean](../../lean/Conjectures/ConwayCroftAngles/Basic.lean) | definitions, transfer to $`\mathbb C`$, sampling and existence of the limits |
| [Covering.lean](../../lean/Conjectures/ConwayCroftAngles/Covering.lean) | de Caen's covering bound for triples (`deCaen`), proved here |
| [LargeAngles.lean](../../lean/Conjectures/ConwayCroftAngles/LargeAngles.lean) | binary labelling and the translation construction |
| [SmallAngles.lean](../../lean/Conjectures/ConwayCroftAngles/SmallAngles.lean) | projection ranks, a discrete Wirtinger inequality and the circle construction |

The small-angle lower bound groups the rays at a point into $`2k`$ sectors of width $`\pi/k`$. This is the same count as the incoming and outgoing edges in the $`k`$ direction classes of the written proof.

## Further remarks of the written pages

| Lean lemma | Statement |
|---|---|
| `F_lower_exceeds`, `F_recurrence_bound` | the lower bound for $`F`$ exceeds $`\frac23 4^{-k}`$, and hence the recurrence bound $`\frac8{27}4^{-k}`$ |
| `G_two_thirds` | $`G(\varepsilon)\ge 2/(3k)`$ |
| `G_sector`, `G_polygon` | the sector bound $`G(\varepsilon)\ge1/\lceil 2\pi/\varepsilon\rceil`$ and the polygon bound $`G(\varepsilon)\le 2\varepsilon/\pi`$, for $`0\lt\varepsilon\lt\pi/3`$ |
| `G_liminf_limsup` | the $`\liminf`$ and $`\limsup`$ form of the bounds on $`\pi G(\varepsilon)/\varepsilon`$ |
| `log_error_bounded` | $`\log F(\pi-\varepsilon)+(\pi/\varepsilon)\log4`$ stays bounded |
| `large_count_bound` | de Caen's bound for the large-angle count of one point set |
| `thin_triangle` | in the triangle $`(0,0),(a,a^2),(1,0)`$ the middle angle tends to $`\pi`$ |
| `repeated_cloud` | the fraction of triples with a repeated cloud tends to $`3/q-2/q^2`$ |

## Not covered

The cited forcing theorem of Erdős and Szekeres at $`2^h`$ points, the steps of the recurrence $`b_j`$, Theorem 7(i) and the remarks about the literature and priority are not formalized. The estimates for arc counts are proved as upper bounds, which is what the construction uses. The optimal constants are not determined, as in the written proof.
