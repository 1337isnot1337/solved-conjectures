import Conjectures.ErdosBalogDistinctCircumradii.Threshold

/-!
# The minimum number of distinct circumradii

Let `P` be a finite set of points of the plane, not all on a line and not all on a circle, and let
`radiusCount P` be the number of different circumradii of its noncollinear triples. The plane is
modeled by `ℂ`. This module collects the formalization of the results on the Erdős–Balog question
about the minimum of `radiusCount P`.

* `inverse_theorem`: a large set with `O(n)` radii is a circle with its center, or lies on a line
  except for one point or two reflected points. In the second case it has at least `n - 5` radii.
* `minimum_and_equality`, `minimum_isLeast`, `minimum_table`: the minimum for large `n` and all
  sets that attain it.
* `minimizers_iff`, `minimizers_outside_polygons_iff`: all minimizers, without assuming that the
  set is admissible.
* `stability`, `asymptotic_stability`: for large `n`, a set with fewer than `3 (n - 1) / 4 - 1` radii
  is a center with vertices of one regular polygon.
* `stability_sharp`: that bound cannot be replaced by a weak inequality when `12 ∣ n - 1`.
* `radiusCount_centered`: the exact count for a center and points of a circle.
* `minimum_outside_polygons`, `fixed_class_minimum`: for large `n`, the minimum when no regular
  polygon supports the set, and the minimum for a center and circle points in a fixed number of
  classes modulo rational turns.

The proof of the inverse theorem uses that `n` points determine `o(n ^ 2)` unit circles with at
least three of the points (Erdős Problem 104). This result, which the written proof cites from the
solution of that problem, is the explicit hypothesis `UnitCircleBound` of every theorem that depends on it. There is no other hypothesis of this kind.
The needed bound for rich lines is proved in the submodules `Segments`, `RichLines` and `PoorPairs`
with crossing numbers. In place of an incidence bound for curves on a Cartesian product, the
submodules `EllipseGrowth` and `ProductGrowth` count consecutive values directly.
-/

namespace ErdosBalogDistinctCircumradii

open Finset
open scoped Pointwise

noncomputable section

/-- The full regular `m`-gon with its center has the minimum number of radii, or one more than that
when the number `m + 1` of points is a multiple of six. -/
theorem full_polygon_radiusCount {P : Finset ℂ} {m : ℕ} (hm : 3 ≤ m) (hP : P.card = m + 1)
    (h : IsCenteredSelection P m) :
    radiusCount P = minimumCount m + if 6 ∣ P.card then 1 else 0 := by
  rw [h.radiusCount_eq (by omega) (by omega), hP, full_polygon_count]

/-- In the centered family, a linear bound for the radii is equivalent to a linear bound for the
difference set. -/
theorem centered_linear_criterion (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn}
    (hA : 3 ≤ A.card) (C : ℕ) :
    (radiusCount (centered c ρ A) ≤ C * A.card → (A - A).card ≤ (2 * C + 1) * A.card) ∧
      ((A - A).card ≤ C * A.card → radiusCount (centered c ρ A) ≤ (C + 1) * A.card) := by
  have h := card_diff_le c hρ hA
  rw [add_mul, add_mul, mul_assoc]
  omega

/-- In the line family, `|L + L| - |L| ≤ R(P) ≤ |L + L| + s`, where `s` is the number of points on
the axis and `L` is the set of the logarithms of `(t - a) ^ 2 + h ^ 2`. -/
theorem line_log_bounds (T : Finset ℝ) {a h : ℝ} (hh : h ≠ 0) {P : Finset ℂ}
    (hP : P = lineSet T a h ∨ P = lineSetTwo T a h) :
    (logSet T a h + logSet T a h).card - (logSet T a h).card ≤ radiusCount P ∧
      radiusCount P ≤ (logSet T a h + logSet T a h).card + T.card := by
  have h1 : lineSet T a h ⊆ P := by
    rcases hP with rfl | rfl
    · exact Subset.rfl
    · exact insert_subset_insert _ (subset_insert _ _)
  have h2 : P ⊆ lineSetTwo T a h := by
    rcases hP with rfl | rfl
    · exact insert_subset_insert _ (subset_insert _ _)
    · exact Subset.rfl
  have := log_sum_lower (P := P) (T := T) (fun t ht => h1 (mem_insert_of_mem (mem_axisSet.mpr ht)))
    hh (h1 (mem_insert_self _ _))
  exact ⟨by omega, log_sum_upper hh h2⟩

/-- In the line family, a linear bound for the radii is equivalent to a linear bound for
`|L + L|`. -/
theorem line_linear_criterion (T : Finset ℝ) {a h : ℝ} (hh : h ≠ 0) {P : Finset ℂ}
    (hP : P = lineSet T a h ∨ P = lineSetTwo T a h) (C : ℕ) :
    (radiusCount P ≤ C * T.card → (logSet T a h + logSet T a h).card ≤ (C + 1) * T.card) ∧
      ((logSet T a h + logSet T a h).card ≤ C * T.card → radiusCount P ≤ (C + 1) * T.card) := by
  have h1 := line_log_bounds T hh hP
  have h2 : (logSet T a h).card ≤ T.card := card_image_le
  rw [add_mul]
  omega

/-- The points around a center lie on a regular polygon exactly when their arguments form one class
modulo rational turns. -/
theorem one_class_iff (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} (hA : 4 ≤ A.card) :
    classCount A = 1 ↔ ∃ N, IsCenteredSelection (centered c ρ A) N := by
  refine ⟨centeredSelection_of_one_class c hρ, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨h3, h4⟩ := (isCenteredSelection_iff hρ hA).mp hN
  obtain ⟨ψ, hψ⟩ := exists_kernelRational
  have hne : A.Nonempty := card_pos.mp (by omega)
  refine le_antisymm ?_ (classCount_pos hne)
  rw [← classCount_eq hψ, card_le_one]
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rw [← sub_eq_zero, ← map_sub, hψ]
  exact ⟨N, by omega, h4 a ha b hb⟩

end

open Finset Filter

/-- The center and at least three vertices of a regular polygon are neither collinear nor
concyclic. -/
theorem IsCenteredSelection.admissible {P : Finset ℂ} {N : ℕ} (h : IsCenteredSelection P N)
    (hP : 4 ≤ P.card) : Admissible P := by
  obtain ⟨c, ρ, A, hρ, rfl, hA, -⟩ := h.exists_param
  exact admissible_centered c hρ (by omega)

/-- The center and at least three vertices of the rotated polygons are neither collinear nor
concyclic. -/
theorem IsRotatedSelection.admissible {P : Finset ℂ} {k h : ℕ} (hr : IsRotatedSelection P k h)
    (hP : 4 ≤ P.card) : Admissible P := by
  obtain ⟨c, ρ, A, hρ, rfl, hA, -⟩ := hr.exists_param
  exact admissible_centered c hρ (by omega)

/-- **All minimizers.** For large `m`, the admissible sets of `m + 1` points with the minimum number
of radii are exactly the sets of a center and `m` vertices of a regular polygon of a listed order.
Every such selection is admissible. -/
theorem minimizers_iff (hU : UnitCircleBound) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ P : Finset ℂ,
    P.card = m + 1 → (Admissible P ∧ radiusCount P = minimumCount m ↔
      ∃ N, IsOptimalOrder m N ∧ IsCenteredSelection P N) := by
  obtain ⟨N₀, hN₀⟩ := minimum_and_equality hU
  refine ⟨max N₀ 3, fun m hm P hP => ?_⟩
  have h1 : N₀ ≤ m := (le_max_left _ _).trans hm
  have h2 : 3 ≤ m := (le_max_right _ _).trans hm
  have key := fun hadm => (hN₀ P (by omega) hadm).2
  rw [hP, Nat.add_sub_cancel] at key
  refine ⟨fun h => (key h.1).mp h.2, ?_⟩
  rintro ⟨N, hN, h⟩
  have hadm := h.admissible (by omega)
  exact ⟨hadm, (key hadm).mpr ⟨N, hN, h⟩⟩

/-- **All minimizers outside the centered regular polygons.** For large `m`, they are exactly the
sets of a center and `m` vertices of two rotated polygons of a listed order. Every such selection
is admissible and no regular polygon supports it. -/
theorem minimizers_outside_polygons_iff (hU : UnitCircleBound) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ P : Finset ℂ, P.card = m + 1 →
      (Admissible P ∧ (¬ ∃ N, IsCenteredSelection P N) ∧
          radiusCount P = classValue 2 (leastOrder m 2) ↔
        ∃ h, IsOptimalClassOrder m 2 h ∧ IsRotatedSelection P 2 h) := by
  obtain ⟨M, hM⟩ := minimum_outside_polygons hU
  refine ⟨max M 12, fun m hm P hP => ?_⟩
  have h1 : M ≤ m := (le_max_left _ _).trans hm
  have h2 : 12 ≤ m := (le_max_right _ _).trans hm
  refine ⟨fun h => (hM m h1 P hP h.1 h.2.1).2.mp h.2.2, ?_⟩
  rintro ⟨h, hh, hr⟩
  obtain ⟨q1, -, q3⟩ := class_minimum_attained_of_optimal le_rfl (by omega) hP hh hr
  exact ⟨hr.admissible (by omega), q3, q1⟩

end ErdosBalogDistinctCircumradii
