# Lean formalization of the Erdős–Purdy–Straus area ratio

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3924) with Claude Sonnet 5.6. OpenAI Codex and Cinna Davis wrote the proofs.

**Status: partial.** The theorems that for every $`n\ge6`$ the least area ratio is $`\lfloor(n-1)/2\rfloor`$, and that the listed sets are the only ones attaining it, are **not** proved in Lean for general $`n`$. Lean proves both for $`n=6`$, proves both for sets with at least $`\lfloor(n-1)/2\rfloor+1`$ points on a line, proves the upper bound and sufficiency for every $`n\ge6`$, and reduces the general theorems to one unproved proposition about odd orders.

The written proofs are [PROOF.md](PROOF.md) and [EQUALITY.md](EQUALITY.md). The [main Lean module](../../lean/Conjectures/ErdosPurdyStrausAreas.lean) imports the modules in [its directory](../../lean/Conjectures/ErdosPurdyStrausAreas/). All names below are in the namespace `ErdosPurdyStrausAreas`.

## Definitions

A finite set of points is a `Finset (ℝ × ℝ)`. `det2 a b c` is the determinant of $`b-a`$ and $`c-a`$, and `triangleArea` is half its absolute value. `HasAreaRatio S r` says that the positive triangle areas of $`S`$ have a least element $`t`$ and a greatest element $`T`$, and that $`r=T/t`$. It holds for no $`r`$ when $`S`$ is on one line.

`rows k X` is the set of points $`(i,0)`$ with $`0\le i\le k`$ together with $`(x,1)`$ with $`x\in X`$. `RowGaps k X` says that any two distinct elements of $`X`$ differ by at least $`1`$ and at most $`k`$. `IsExtremalShape n S` says that an affine equivalence maps $`S`$ to such a set with $`k=\lfloor(n-1)/2\rfloor`$ and $`n-k-1`$ elements in $`X`$ satisfying `RowGaps k X`, or $`n=7`$ and the image is the centred hexagon, or $`n=9`$ and the image is the grid $`\{0,1,2\}^2`$.

## The unproved proposition

**Lean excerpt**

```lean
def OddGeneralPosition : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ S : Finset Pt, S.card = 2 * k + 1 →
    (∀ p q : Pt, p ≠ q → (S.filter fun x => det2 p q x = 0).card ≤ k) →
    ∀ r : ℝ, HasAreaRatio S r → r ≤ k →
      (k = 3 ∧ ∃ f : Pt ≃ᵃ[ℝ] Pt, S.image f = hexagon) ∨
      (k = 4 ∧ ∃ f : Pt ≃ᵃ[ℝ] Pt, S.image f = grid)
```

In words: let $`k\ge3`$ and let $`2k+1`$ points, at most $`k`$ on any line, have area ratio at most $`k`$. Then they are an affine image of the centred hexagon with $`k=3`$, or of the grid with $`k=4`$.

No published theorem is being assumed here. This is the main case analysis of the written proofs (§2 to §7 of the equality proof). Two theorems take it as a hypothesis.

**Lean excerpt**

```lean
theorem sharp_ratio_of_oddGeneralPosition (H : OddGeneralPosition) {n : ℕ} (hn : 6 ≤ n) :
    IsLeast {x : ℝ | ∃ S : Finset Pt, S.card = n ∧ HasAreaRatio S x}
      (((n - 1) / 2 : ℕ) : ℝ)

theorem equality_cases_of_oddGeneralPosition (H : OddGeneralPosition) {n : ℕ} (hn : 6 ≤ n)
    {S : Finset Pt} (hS : S.card = n) (r : ℝ) :
    (HasAreaRatio S r ∧ r ≤ (((n - 1) / 2 : ℕ) : ℝ)) ↔
      r = (((n - 1) / 2 : ℕ) : ℝ) ∧ IsExtremalShape n S
```

## Proved without that hypothesis

### Six points

**Lean excerpt**

```lean
theorem sharp_ratio_six :
    IsLeast {x : ℝ | ∃ S : Finset Pt, S.card = 6 ∧ HasAreaRatio S x} 2

theorem equality_cases_six {S : Finset Pt} (hS : S.card = 6) (r : ℝ) :
    (HasAreaRatio S r ∧ r ≤ 2) ↔ r = 2 ∧ ∃ f : Pt ≃ᵃ[ℝ] Pt, ∃ X : Finset ℝ,
      X.card = 3 ∧ RowGaps 2 X ∧ S.image f = rows 2 X
```

### Constructions, long lines and affine maps

* `exists_card_hasAreaRatio`: for every $`n\ge3`$ some $`n`$ points have ratio $`\lfloor(n-1)/2\rfloor`$.
* `IsExtremalShape.hasAreaRatio`: for $`n\ge6`$ every set in the three families has ratio $`\lfloor(n-1)/2\rfloor`$.
* `line_card_le_of_ratio_le`: if the ratio is at most an integer $`k\ge1`$, no line holds more than $`k+1`$ points.
* `classification_of_long_line`: for $`n\ge6`$ and $`k=\lfloor(n-1)/2\rfloor`$, if $`n`$ points have ratio at most $`k`$ and some line holds at least $`k+1`$ of them, then the ratio is $`k`$ and the set is an affine image of two rows.
* `HasAreaRatio.mono`: a subset that has a ratio has one no larger. `HasAreaRatio.image`: affine equivalences preserve the ratio.

### Affine classes and examples

* `rows_even_equivalent`: with $`k+1`$ points on the second row and admissible gaps, the set is equivalent to the one with unit gaps.
* `rows_odd_equivalent_iff`: for $`k\ge3`$ and second rows $`X,Y`$ of $`k`$ points, the two sets are equivalent exactly when $`Y`$ is a translate of $`X`$ or of $`-X`$. This is the statement about gap lists up to reversal. Admissible gaps are not needed for it.
* `hexagon_hasAreaRatio`, `grid_hasAreaRatio`: ratios $`3`$ and $`4`$. `hexagon_line_card_le`, `grid_line_card_le`: neither has four points on a line.
* `pentagon_hasAreaRatio`: five explicit points of an affine regular pentagon have ratio the golden ratio, which is less than $`2`$. The identity of the golden ratio with $`2\cos(\pi/5)`$ is not restated.

### Blaschke's triangle theorem

`area_le_of_triangle_le`: if $`K`$ is a compact convex set in the plane, $`T\ge0`$, and no triangle with vertices in $`K`$ has area above $`T`$, then the area of $`K`$ is at most $`\frac{4\pi}{3\sqrt3}T`$. `area_convexHull_le` is the version for the convex hull of a finite set, with the bound assumed only for triangles on the set.

The proof differs from Appendix A of the written proof. It averages Sas's inscribed triangles over a rotation and uses no symmetrization.

### Local estimates

These are steps of the general case. They are stated on their own and are not assembled.

* `corner_bounds`: the corner bounds $`e\ge p+q-1`$ and, for $`p,q\ge2`$, $`e\ge(\sqrt{p-1}+\sqrt{q-1})^2`$, with the two sides taken as coordinate unit segments.
* `volume_hull_le_of_corner`: the enclosing square behind the upper bound for a corner triangle.
* `cube_root_chord`: the chord estimate for the cube root. `cube_root_corner`: the estimate $`e^{1/3}\ge p^{1/3}+q^{1/3}-1`$ for integers $`1\le p,q\le5`$.
* `pentagon_area_le`: in barycentric coordinates, with $`e,f\ge0`$ and no triangle on the five points larger than the reference one, $`1+e+f\le\sqrt5`$. That this number is the ratio of hull area to triangle area is not proved.
* `seven_boundary_false`: the two-line identity and contradiction for the last configuration with seven boundary points, from the stated determinant ranges.

## Differences from the written proofs

For six points Lean takes a largest triangle as the standard one and shows that the other three points lie beyond three different sides, so that four disjoint triangles exceed the Blaschke bound.

For even orders Lean deletes one point at a time, as in §8 of the equality proof, but concludes differently. Each deletion leaves a set that is centrally symmetric about one of its points, and the lexicographically greatest point of the whole set cannot be such a centre. The same reduction also gives the even minimum, so both general theorems use only the odd proposition.

## Not formalized

* The second geometric inequality, on the sum of the cube roots of the corner areas (Appendix B, with Trela's estimate).
* The triangulation face counts, and with them the bounds on the number of boundary points.
* The strip estimate next to a side.
* The ear bound $`e\le 2T^2/A\le k`$ as a statement about the hull, and the corner estimate with denominator $`D`$ (equation (7) of the equality proof) beyond the range covered by the chord estimate.
* The reduction of a general hull to the local estimates, and the case analysis over the number of hull vertices, including the numerical tables.
* The argument for seven points with six on the boundary.
* Consequently, both theorems for $`n\ge7`$ for sets with at most $`\lfloor(n-1)/2\rfloor`$ points on every line.

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
