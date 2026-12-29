# Lean formalization of the minimum number of distinct circumradii

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3858) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The formalization covers the theorems in [the written proof](PROOF.md) under one explicit hypothesis, the subquadratic bound for unit circles from Erdős Problem 104. The formalization is therefore partial. The counts for a center and points on a circle, the arithmetic table and the bound on rich lines do not use this hypothesis.

[Lean source of the main module](../../lean/Conjectures/ErdosBalogDistinctCircumradii.lean)

[Folder with the submodules](../../lean/Conjectures/ErdosBalogDistinctCircumradii)

All names below are in the namespace `ErdosBalogDistinctCircumradii`.

## Definitions

* The plane is `ℂ` with its usual distance. A point set is a `Finset ℂ`.
* `Admissible P` says that `P` is not contained in a line (Mathlib's `Collinear ℝ`) and not contained in a circle (Mathlib's `EuclideanGeometry.Cospherical`).
* `radii P` is the set of circumradii of the noncollinear triples of `P`, and `radiusCount P` is its cardinality. The set is finite by `radii_finite`. The theorem `radii_eq_circumradius` identifies it with the set of Mathlib circumradii of the triangles with vertices in `P`.
* `IsCenteredSelection P N` says that $`N\ge3`$ and that `P` consists of a point $`c`$ and of solutions of $`(z-c)^N=a`$ for one $`a\ne0`$. These are the center and some vertices of a regular $`N`$-gon.
* `polygonCount N` is $`b(N)=\lceil N/2\rceil-\mathbf 1_{3\mid N}`$. `minimumCount m` and `IsOptimalOrder m N` are the minimum and the orders in the table of the source.
* `Turn` is $`\mathbb R/\mathbb Z`$. `centered c ρ A` is the set of the point $`c`$ and the points of the circle of radius $`\rho`$ around it with arguments in the finite set $`A`$, measured in turns.
* `IsRotatedSelection P k h` says that $`h\ge1`$ and that `P` consists of a point $`c`$ and of solutions of $`(z-c)^h=au^j`$ for $`0\le j\lt k`$, where $`a\ne0`$, $`\lvert u\rvert=1`$ and $`u`$ is not a root of unity. These are points of $`k`$ regular $`h`$-gons on one circle. Consecutive polygons differ by one rotation that is irrational in turns.
* `HasClasses P k` says that `P` consists of a center and circle points whose arguments form $`k`$ classes modulo rational turns.
* `classValue k h` is $`b_k(h)=\lceil(2k-1)h/2\rceil-\mathbf 1_{3\mid h}`$, and `leastOrder m k` is $`\lceil m/k\rceil`$.

## The hypothesis

**Lean excerpt**

```lean
def UnitCircleBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
    (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2
```

Here `unitCircleCount P` is the number of distinct unit circles that contain at least three points of `P`. This is the statement $`U(n)=o(n^2)`$ that the written proof cites from the solution of Erdős Problem 104. It is not proved here.

## Theorems that assume `UnitCircleBound`

* `inverse_theorem`. For every real $`B`$ there is $`N`$ such that every admissible set of $`n\ge N`$ points with at most $`Bn`$ radii has one of two forms. In the first, all points but one lie on a circle and the remaining point is its center. In the second, a rotation and translation take all but one point, or all but two points, to the real axis. Two exceptions are $`(a,h)`$ and $`(a,-h)`$ with $`h\ne0`$. In the second form there are at least $`n-5`$ radii.
* `stability`. For large $`n`$ and $`m=n-1`$, an admissible set with $`R(P)\lt 3m/4-1`$ is a centered selection of an order $`N`$ with $`m\le N\le 2R(P)+2\lt 3m/2`$.
* `asymptotic_stability`. Along a sequence of admissible sets with $`n\to\infty`$ and $`R(P)\le(1/2+o(1))n`$, eventually each set is a centered selection of an order $`N\ge n-1`$, and $`(N-(n-1))/n\to0`$.
* `minimum_and_equality`. For large $`n`$, every admissible set has at least `minimumCount (n - 1)` radii. Equality holds exactly when the set is a centered selection of an order listed in the table.
* `minimizers_iff` and `minimizers_outside_polygons_iff`. The equality cases of `minimum_and_equality` and `minimum_outside_polygons`, stated without assuming that the set is admissible. Every listed selection is admissible.
* `minimum_isLeast`. For large $`m`$, `minimumCount m` is the least value of `radiusCount` over admissible sets of $`m+1`$ points.
* `minimum_outside_polygons` and `minimum_outside_polygons_isLeast`. For large $`m`$, consider the admissible sets of $`m+1`$ points that are not centered selections of any order. With $`h_0=\lceil m/2\rceil`$ their least number of radii is

```math
\left\lceil\frac{3h_0}{2}\right\rceil-\mathbf 1_{3\mid h_0}.
```

The first theorem also gives the equality cases. They are the sets with `IsRotatedSelection P 2 h`, where $`h=h_0`$, or $`h_0\equiv5\pmod 6`$ and $`h=h_0+1`$.

## Theorems without this hypothesis

* `minimumCount_isLeast` and `minimum_table`. For $`m\ge1`$, `minimumCount m` is $`\min_{N\ge m}b(N)`$. The second theorem states every row of the table.
* `minimum_attained_of_optimal` and `minimum_attained`. For $`m\ge3`$, every centered selection of a listed order has `minimumCount m` radii, and such admissible sets exist.
* `optimalOrder_isLeast`. For at least five points, a listed order is the least order of a regular polygon that supports the set. By `IsCenteredSelection.order_dvd` the other orders are its multiples.
* `full_polygon_radiusCount`. For $`m\ge3`$, the full regular $`m`$-gon with its center has the minimum count, plus one if $`6\mid m+1`$.
* `radiusCount_centered`. This is formula (1) of the source. If $`\lvert A\rvert\ge3`$ and $`D=A-A`$, then $`R(P)=\lceil\lvert D\rvert/2\rceil-\mathbf 1_{1/3\in D}`$.
* `small_diff`. If $`2\lvert A-A\rvert\lt3\lvert A\rvert`$, then $`A-A`$ is the subgroup of its order.
* `IsCenteredSelection.radiusCount_eq`. A centered selection of order $`N`$ with $`m\ge3`$ vertices and $`N\lt2m`$ has $`b(N)`$ radii.
* `line_configuration_lower`. A line configuration of $`n`$ points has at least $`n-5`$ radii.
* `line_log_bounds`, `line_linear_criterion` and `centered_linear_criterion`. These are the bounds $`\lvert L+L\rvert-\lvert L\rvert\le R(P)\le\lvert L+L\rvert+s`$ and the two criteria for a linear number of radii.
* `class_difference_bound`. This is estimate (3) of the source, $`\lvert D\rvert\ge(2-1/k)m`$ for $`k`$ classes, multiplied by $`k`$.
* `fixed_class_minimum` and `fixed_class_attained`. Fix $`k\ge2`$. For large $`m`$, sets with exactly $`k`$ classes have at least $`b_k(\lceil m/k\rceil)`$ radii, with the equality cases of the source. The value is attained for every $`m\ge3k^2`$ by an admissible set that is not a centered selection.
* `one_class_iff`. With at least four circle points, there is one class exactly when some regular polygon supports the set.
* `stability_sharp`. If $`m>0`$ and $`12\mid m`$, two full regular $`(m/2)`$-gons can be placed on one circle an irrational number of turns apart. Together with their center they give exactly $`3m/4-1`$ radii, and no regular polygon supports them.

## Differences from the written proof

* The bound of Payne and Wood for lines with two or three points is not assumed. The module proves a bound of Szemerédi–Trotter strength for rich lines with crossing numbers and sampling. It gives a line or circle through at least $`n/2000`$ points instead of half of them, which suffices for the inverse theorem.
* The incidence bound $`K\gg s^{11/10}`$ of Section 3 for curves on a Cartesian product is not formalized. The theorems `bil_growth` and `product_growth` take its place in Sections 5 and 4. They count consecutive values and give the bounds $`s^7\le CK^6`$ and $`s^5\le CK^4`$ with explicit constants.
* The thresholds for large $`n`$ in the theorems that assume `UnitCircleBound` are existence statements. No numerical value is claimed.
