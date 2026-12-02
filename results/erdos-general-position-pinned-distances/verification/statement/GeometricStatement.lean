import Conjectures.ErdosPinnedDistanceTheorem
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! Compare the two one-third conclusions with their geometric formulations. -/

namespace ErdosPinnedDistances.StatementCheck

open Finset EuclideanGeometry
open scoped BigOperators
noncomputable section
open Classical

/-- The set of strictly positive real distances attained from a given pin. -/
def positiveDistances (P : Finset Plane) (p : Plane) : Set ℝ :=
  {r | 0 < r ∧ ∃ q ∈ P, dist p q = r}

theorem positiveDistances_eq (P : Finset Plane) (p : Plane) :
    positiveDistances P p = ↑(radii P p) := by
  ext r
  constructor
  · rintro ⟨hr, q, hq, rfl⟩
    exact mem_image.mpr ⟨q, mem_erase.mpr ⟨(dist_pos.mp hr).symm, hq⟩, rfl⟩
  · intro hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    exact ⟨dist_pos.mpr (mem_erase.mp hq).1.symm, q, (mem_erase.mp hq).2, rfl⟩

theorem positiveDistances_ncard (P : Finset Plane) (p : Plane) :
    (positiveDistances P p).ncard = pinnedCount P p := by
  simp [positiveDistances_eq, pinnedCount]

theorem noThree_iff (P : Finset Plane) :
    NoThreeCollinear P ↔ ∀ T ⊆ P, T.card = 3 → ¬ Collinear ℝ (T : Set Plane) := by
  constructor
  · intro h T hT hc
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hc
    simpa using h a (hT (by simp)) b (hT (by simp)) c (hT (by simp)) hab hac hbc
  · intro h a ha b hb c hc hab hac hbc
    let T : Finset Plane := {a, b, c}
    have hT : T ⊆ P := by
      intro x hx
      simp only [T, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    simpa [T] using h T hT (card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)

theorem noFour_iff (P : Finset Plane) :
    NoFourCocircular P ↔ ∀ T ⊆ P, T.card = 4 → ¬ Concyclic (T : Set Plane) := by
  constructor
  · intro h T hT hc hcircle
    obtain ⟨c, r, hcr⟩ := hcircle.Cospherical
    have hs : T ⊆ P.filter (fun p => dist c p = r) := by
      intro p hp
      exact mem_filter.mpr ⟨hT hp, (dist_comm c p).trans (hcr p hp)⟩
    have := (card_le_card hs).trans (h c r)
    omega
  · intro h c r
    by_contra! hlarge
    obtain ⟨T, hT, hc⟩ := Finset.le_card_iff_exists_subset_card.mp
      (show 4 ≤ (P.filter (fun p => dist c p = r)).card by omega)
    apply h T (hT.trans (filter_subset _ _)) hc
    refine ⟨⟨c, r, ?_⟩, coplanar_of_finrank_eq_two _ (by simp [Plane])⟩
    intro p hp
    exact (dist_comm p c).trans (mem_filter.mp (hT hp)).2

/-- The normalization in displays (3) and (5) on p. 168 of Erdős (1987).
Both strict inequalities use the same absolute improvement and size cutoff. -/
def geometricStatement : Prop :=
  ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ P : Finset Plane, N ≤ P.card →
    ((∀ T ⊆ P, T.card = 3 → ¬ Collinear ℝ (T : Set Plane)) ∨
      (∀ T ⊆ P, T.card = 4 → ¬ Concyclic (T : Set Plane))) →
    (1 + c) * (P.card : ℝ)^2 / 3 < ∑ p ∈ P, ((positiveDistances P p).ncard : ℝ) ∧
    ∃ p ∈ P, (1 + c) * P.card / 3 < (positiveDistances P p).ncard

theorem geometricStatement_iff : geometricStatement ↔ MeanGap := by
  constructor
  · rintro ⟨c, N, hc, h⟩
    refine ⟨c / 3, N, by positivity, fun P hN hg => ?_⟩
    have hh := (h P hN (hg.imp (noThree_iff P).mp (noFour_iff P).mp)).1
    rw [show (1 / 3 + c / 3) * (P.card : ℝ)^2 = (1 + c) * P.card^2 / 3 by ring]
    simpa only [totalCount, positiveDistances_ncard] using hh
  · rintro ⟨η, N, hη, h⟩
    refine ⟨3 * η, N, by positivity, fun P hN hg => ?_⟩
    have hm := h P hN (hg.imp (noThree_iff P).mpr (noFour_iff P).mpr)
    have coeff (x : ℝ) : (1 + 3 * η) * x / 3 = (1 / 3 + η) * x := by ring
    simpa only [coeff, totalCount, positiveDistances_ncard] using And.intro hm (large_pin_of_mean hm)

/-- Both bounds in the geometric formulation of Erdős’s one-third question. -/
theorem erdos_one_third_geometric : geometricStatement := geometricStatement_iff.mpr meanGap

end
end ErdosPinnedDistances.StatementCheck
