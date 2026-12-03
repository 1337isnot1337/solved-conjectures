import Conjectures.ErdosPinnedDistanceHullProduct
import Conjectures.ErdosPinnedDistanceNoFourSequence

/-! The manuscript's hull statistic counts extreme points after independent uniform
sampling with replacement. Its lower bound is uniform over all fixed sample sizes
at least fourteen and over all near-extremal sequences. -/

namespace ErdosPinnedDistances.HullSampling
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section
open Classical

theorem eventual_iid_hull_fraction :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℕ → Finset Plane), NearExtremal P →
      ∀ m : ℕ, 14 ≤ m → ∀ᶠ n in atTop, δ ≤
        independentAverage (P n) m (fun v => ((hullVertices (sampleSites v)).card : ℝ)) / m := by
  obtain ⟨c, hc, H⟩ := eventual_hull_fraction
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro P near m hm
  have lines (n : ℕ) (a b : Plane) (hab : a ≠ b) :
      ((P n).filter (fun x => Collinear ℝ ({a,b,x} : Set Plane))).card ≤ maxLineSites (P n) := by
    apply Finset.le_sup (f := card)
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨a, b -ᵥ a, ?_⟩
    intro x hx
    have h : x ∈ line[ℝ, a, b] := (mem_filter.mp hx).2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    exact ⟨t, ht.symm⟩
  have hs := H P (fun n => maxLineSites (P n)) near.noFour
    (fun n a _ b _ hab => lines n a b hab) near.growth near.exceptional near.lineFraction m hm
  filter_upwards [hs, near.growth.eventually_ge_atTop (2*m^2)] with n hfrac hsize
  have hi := half_average_independent (P n) m (by omega) hsize
    (fun S => ((hullVertices S).card : ℝ)) (fun _ => Nat.cast_nonneg _)
  calc
    c / 2 ≤ hullFraction (P n) m / 2 := by gcongr
    _ = (sampleAverage (P n) m (fun S => ((hullVertices S).card : ℝ)) / 2) / m :=
      div_right_comm _ _ _
    _ ≤ _ := div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

/-- In the product probability law of uniform sites, the expected fraction of hull
vertices has a positive lower limit for every fixed sample size at least fourteen. -/
theorem liminf_iid_hull_fraction :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty),
      NearExtremal P → ∀ m : ℕ, 14 ≤ m →
      δ ≤ liminf (fun n => (∫ v : Fin m → Plane, ((hullVertices (sampleSites v)).card : ℝ)
        ∂(Measure.pi (fun _ : Fin m => (empirical (P n) (hp n) id : Measure Plane)))) / m) atTop := by
  obtain ⟨δ, hδ, H⟩ := eventual_iid_hull_fraction
  refine ⟨δ, hδ, ?_⟩
  intro P hp near m hm
  let f (v : Fin m → Plane) : ℝ := (hullVertices (sampleSites v)).card
  have law (n : ℕ) := independentAverage_integral (P n) (hp n) m id f
  change δ ≤ liminf (fun n => (∫ v, f v ∂_) / m) atTop
  simp only [← law]
  apply le_liminf_of_le _ (H P near m hm)
  apply isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ))
  intro n
  have hcount (v : Fin m → P n) : f (fun i => v i) ≤ m := by
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset ..)).trans (card_image_le.trans_eq (by simp))
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  apply (div_le_one hm').mpr
  unfold independentAverage
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr (hp n))) _)).mpr
  exact (sum_le_sum (fun v _ => hcount v)).trans_eq (by simp [mul_comm])

end
end ErdosPinnedDistances.HullSampling

#print axioms ErdosPinnedDistances.HullSampling.liminf_iid_hull_fraction
