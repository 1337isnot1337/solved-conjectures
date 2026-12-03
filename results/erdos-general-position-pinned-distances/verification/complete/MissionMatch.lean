/-
The Formal Conjectures statements and definitions are adapted from the works
of The Formal Conjectures Authors, copyright 2025–2026, under the Apache License
2.0, https://www.apache.org/licenses/LICENSE-2.0. The proofs here use the
solved-conjectures pinned-distance theorem.
-/
import Conjectures.ErdosPinnedDistanceTheorem
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! Independent statements of the project target and the Formal Conjectures
formulation of Erdős 654(ii). The local namespace keeps the audit independent
of declarations in the upstream questions catalogue.

Sources at Formal Conjectures revision `339eb89fa3ccad70e71e864ec31b33ec5810345e`:
* [Problem 654, part (ii)](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjectures/ErdosProblems/654.lean#L62-L64)
* [NoFourConcyclic](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjecturesForMathlib/Geometry/2d.lean#L219-L220)
* [distinctDistancesFrom](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjecturesForMathlib/Geometry/Metric.lean#L61-L62)
-/

namespace PinnedDistanceMission
open Filter EuclideanGeometry
noncomputable section
open Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The mission target spelled out with the two geometric alternatives and the
number of distinct positive distances as a finite-image cardinality. -/
theorem mission_mean :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card →
      ((∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
          ¬Collinear ℝ ({a, b, c} : Set Plane)) ∨
       (∀ (c : Plane) (r : ℝ), (P.filter (fun y => dist c y = r)).card ≤ 3)) →
      (1/3 + η) * (P.card : ℝ)^2 < ∑ x ∈ P, (((P.erase x).image (dist x)).card : ℝ) :=
  ErdosPinnedDistances.meanGap

/-- Under the circle hypothesis alone, the average and a single pin have
the same strict improvement and threshold. -/
theorem primitive_mean_and_pin :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card →
      (∀ (c : Plane) (r : ℝ), (P.filter (fun y => dist c y = r)).card ≤ 3) →
      (1/3 + η) * (P.card : ℝ)^2 < ∑ x ∈ P, (((P.erase x).image (dist x)).card : ℝ) ∧
      ∃ x ∈ P, (1/3 + η) * (P.card : ℝ) < ((P.erase x).image (dist x)).card :=
  ErdosPinnedDistances.erdos_654_one_third

theorem radius_positive (P : Finset Plane) (x : Plane) {r : ℝ}
    (hr : r ∈ (P.erase x).image (dist x)) : 0 < r := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
  exact dist_pos.mpr (Finset.mem_erase.mp hy).1.symm

namespace FormalConjectures

def NoFourConcyclic (X : Set Plane) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

def distinctDistancesFrom {X : Type*} [MetricSpace X] (points : Finset X) (pt : X) : ℕ :=
  ((points.erase pt).image fun x => dist x pt).card

theorem circle_cap_iff (A : Finset Plane) :
    NoFourConcyclic (A : Set Plane) ↔ ErdosPinnedDistances.NoFourCocircular A := by
  constructor
  · intro h c r
    by_contra! bad
    obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq (s := A.filter (fun x => dist c x = r))
      (n := 4) (by omega)
    apply h T (fun _ hx => (Finset.mem_filter.mp (hT hx)).1) (by simpa using hcard)
    exact ⟨c,r,fun x hx => (dist_comm x c).trans (Finset.mem_filter.mp (hT hx)).2⟩
  · intro h T hT hcard
    rintro ⟨c,r,hcircle⟩
    have sub : T ⊆ ((A.filter (fun x => dist c x = r) : Finset Plane) : Set Plane) :=
      fun x hx => Finset.mem_filter.mpr ⟨hT hx,(dist_comm c x).trans (hcircle x hx)⟩
    have card := Set.ncard_le_ncard sub (Finset.finite_toSet _)
    rw [hcard,Set.ncard_coe_finset] at card
    exact (by decide : ¬4 ≤ 3) (card.trans (h c r))

theorem distance_count_eq (A : Finset Plane) (x : Plane) :
    distinctDistancesFrom A x = ErdosPinnedDistances.pinnedCount A x := by
  have symm : (fun y : Plane => dist y x) = dist x := funext fun y => dist_comm y x
  unfold distinctDistancesFrom ErdosPinnedDistances.pinnedCount ErdosPinnedDistances.radii
  rw [symm]
  congr 1
  ext r
  simp only [Finset.mem_image,Finset.mem_erase]

theorem erdos_654.parts.ii :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset Plane, A.card = n → NoFourConcyclic A →
      ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ) := by
  obtain ⟨c,N,hc,H⟩ := ErdosPinnedDistances.erdos_654_one_third
  refine ⟨c,hc,Filter.eventually_atTop.mpr ⟨N,?_⟩⟩
  rintro _ hn A rfl hA
  obtain ⟨x,hx,Hx⟩ := (H A hn ((circle_cap_iff A).mp hA)).2
  exact ⟨x,hx,by simpa only [distance_count_eq] using Hx⟩

end FormalConjectures

end
end PinnedDistanceMission

#print axioms PinnedDistanceMission.mission_mean
#print axioms PinnedDistanceMission.primitive_mean_and_pin
#print axioms PinnedDistanceMission.FormalConjectures.erdos_654.parts.ii
