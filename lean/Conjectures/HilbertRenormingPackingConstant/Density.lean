import Conjectures.HilbertRenormingPackingConstant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Packing density and `γ(ℓ₂ⁿ) ≥ δ_n^{-1/n}` (Section 2)

A packing of unit balls in `ℝⁿ` is given by a 2-separated set `C` of centres. Its upper density
is `limsup_{S → ∞} vol((⋃_{c ∈ C} B(c, 1)) ∩ B(0, S)) / vol(B(0, S))`. The predicate
`PackingDensityLE C δ` says that this upper density is at most `δ`, written without `limsup`:
for every `ε > 0` the ratio is at most `δ + ε` for all large `S`.
-/

namespace HilbertRenormingPackingConstant

open Metric Set Filter MeasureTheory Topology

/-- The upper density of the packing of open unit balls centred at `C` is at most `δ`. -/
def PackingDensityLE {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ S in atTop,
    volume.real ((⋃ c ∈ C, ball c 1) ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) S) /
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) S) ≤ δ + ε

/-- Section 2: if `D ⊆ ℝⁿ` is 2-separated and `r`-dense and the packing density of `D` is at
most `δ`, then `r^{-n} ≤ δ`, i.e. `1 ≤ δ rⁿ`. -/
theorem one_le_density_mul_pow {n : ℕ} (hn : 0 < n) {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsSep D) {r : ℝ} (hr : 0 < r) (hDr : IsDenseBy r D) {δ : ℝ}
    (hδ : PackingDensityLE D δ) : 1 ≤ δ * r ^ n := by
  classical
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (by rw [hfin]; exact hn)
  set v := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have hcb : ∀ (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}, 0 ≤ t → volume.real (closedBall x t) = t ^ n * v := fun x t ht => by
    rw [Measure.addHaar_real_closedBall volume x ht, hfin]
  have hb1 : ∀ x : EuclideanSpace ℝ (Fin n), volume.real (ball x 1) = v := fun x => by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball, hcb x zero_le_one, one_pow, one_mul]
  -- the key estimate for one radius
  have key : ∀ s : ℝ, 0 ≤ s →
      s ^ n / (r ^ n * (s + r + 1) ^ n) ≤
        volume.real ((⋃ c ∈ D, ball c 1) ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) (s + r + 1)) /
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) (s + r + 1)) := by
    intro s hs
    have hF : (D ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) (s + r)).Finite :=
      sep_inter_finite hD (isCompact_closedBall _ _)
    set F := hF.toFinset with hFdef
    have hmemF : ∀ d, d ∈ F ↔ d ∈ D ∧ ‖d‖ ≤ s + r := fun d => by
      rw [hFdef, Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall, dist_zero_right]
    set N : ℝ := (F.card : ℝ)
    -- covering: `sⁿ ≤ N rⁿ`
    have hcov : closedBall (0 : EuclideanSpace ℝ (Fin n)) s ⊆ ⋃ d ∈ F, closedBall d r := by
      intro x hx
      rw [mem_closedBall, dist_zero_right] at hx
      obtain ⟨d, hd, hxd⟩ := hDr x
      have : ‖d‖ ≤ s + r := by
        calc ‖d‖ = ‖x - (x - d)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x - d‖ := norm_sub_le _ _
          _ ≤ s + r := add_le_add hx hxd
      exact mem_biUnion ((hmemF d).2 ⟨hd, this⟩) (by rw [mem_closedBall, dist_eq_norm]; exact hxd)
    have h1 : s ^ n * v ≤ N * (r ^ n * v) := by
      have hfinU : volume (⋃ d ∈ F, closedBall d r) ≠ ⊤ :=
        (F.isCompact_biUnion fun d _ => isCompact_closedBall d r).measure_lt_top.ne
      calc s ^ n * v = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) s) := (hcb 0 hs).symm
        _ ≤ volume.real (⋃ d ∈ F, closedBall d r) := measureReal_mono hcov hfinU
        _ ≤ ∑ d ∈ F, volume.real (closedBall d r) := measureReal_biUnion_finset_le _ _
        _ = N * (r ^ n * v) := by
          rw [Finset.sum_congr rfl fun d _ => hcb d hr.le, Finset.sum_const, nsmul_eq_mul]
    -- packing: `N v ≤ vol(U ∩ B(0, S))`
    set S := s + r + 1
    have hS0 : 0 ≤ S := by positivity
    have hsub : (⋃ d ∈ F, ball d 1) ⊆ (⋃ c ∈ D, ball c 1) ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) S := by
      intro x hx
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
      have hd' := (hmemF d).1 hd
      refine ⟨mem_biUnion hd'.1 hxd, ?_⟩
      rw [mem_ball, dist_eq_norm] at hxd
      rw [mem_closedBall, dist_zero_right]
      calc ‖x‖ = ‖d + (x - d)‖ := by congr 1; abel
        _ ≤ ‖d‖ + ‖x - d‖ := norm_add_le _ _
        _ ≤ S := by linarith [hd'.2]
    have hdisj : (F : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint fun d => ball d 1 := by
      intro d hd d' hd' hne
      refine ball_disjoint_ball ?_
      rw [dist_eq_norm]
      norm_num
      exact hD d ((hmemF d).1 hd).1 d' ((hmemF d').1 hd').1 hne
    have h2 : N * v ≤ volume.real ((⋃ c ∈ D, ball c 1) ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) S) := by
      have hfinS : volume ((⋃ c ∈ D, ball c 1) ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) S) ≠ ⊤ :=
        ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
      calc N * v = ∑ d ∈ F, volume.real (ball d 1) := by
            rw [Finset.sum_congr rfl fun d _ => hb1 d, Finset.sum_const, nsmul_eq_mul]
        _ = volume.real (⋃ d ∈ F, ball d 1) :=
            (measureReal_biUnion_finset hdisj (fun d _ => measurableSet_ball)).symm
        _ ≤ _ := measureReal_mono hsub hfinS
    rw [hcb 0 hS0]
    have hSn : 0 < S ^ n := by positivity
    have hrn : 0 < r ^ n := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1' : s ^ n ≤ N * r ^ n := by nlinarith
    calc s ^ n * (S ^ n * v) ≤ (N * r ^ n) * (S ^ n * v) := by gcongr
      _ = (N * v) * (r ^ n * S ^ n) := by ring
      _ ≤ _ := by gcongr
  -- passing to the limit
  set a := 1 / r ^ n with ha
  have hrn : 0 < r ^ n := by positivity
  have ha0 : 0 < a := by positivity
  have hε : ∀ ε : ℝ, 0 < ε → ε < 1 → a * (1 - ε) ≤ δ + ε := by
    intro ε hε0 hε1
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (hδ ε hε0)
    set s := max (max S₀ 0) (n * (r + 1) / ε) with hs
    have hs0 : 0 ≤ s := (le_max_left _ _).trans' (le_max_right _ _)
    have hsS : S₀ ≤ s + r + 1 := by
      have : S₀ ≤ s := (le_max_left _ _).trans (le_max_left _ _)
      linarith
    have hS := hS₀ _ hsS
    have hk := key s hs0
    set S := s + r + 1 with hSdef
    have hSpos : 0 < S := by positivity
    have hbig : n * (r + 1) / S ≤ ε := by
      rw [div_le_iff₀ hSpos]
      have : n * (r + 1) / ε ≤ s := le_max_right _ _
      rw [div_le_iff₀ hε0] at this
      nlinarith
    have hbern : 1 - ε ≤ (s / S) ^ n := by
      have h := one_add_mul_le_pow (a := -((r + 1) / S)) (by
        have : (r + 1) / S ≤ 1 := by rw [div_le_one hSpos]; linarith
        linarith) n
      have he : 1 + -((r + 1) / S) = s / S := by field_simp; ring
      rw [he] at h
      have : (n : ℝ) * -((r + 1) / S) = -(n * (r + 1) / S) := by ring
      linarith
    have hq : s ^ n / (r ^ n * S ^ n) = a * (s / S) ^ n := by
      rw [ha, div_pow]; field_simp
    rw [hq] at hk
    have : a * (1 - ε) ≤ a * (s / S) ^ n := mul_le_mul_of_nonneg_left hbern ha0.le
    linarith
  have haδ : a ≤ δ := by
    by_contra hlt
    push Not at hlt
    set ε := min (1 / 2) ((a - δ) / (2 * (a + 1))) with hεdef
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h := hε ε hε0 hε1
    have : ε * (2 * (a + 1)) ≤ a - δ := by
      have := min_le_right (1 / 2 : ℝ) ((a - δ) / (2 * (a + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      exact this
    nlinarith
  rw [ha, div_le_iff₀ hrn] at haδ
  linarith

/-- `γ(ℓ₂ⁿ) ≥ δ^{-1/n}` when every packing of unit balls in `ℝⁿ` has upper density at most
`δ`. -/
theorem density_le_gamma {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsSep C → PackingDensityLE C δ) :
    (1 / δ) ^ (1 / (n : ℝ)) ≤ gamma (EuclideanSpace ℝ (Fin n)) := by
  refine le_gamma fun r hr D hD hDr => ?_
  have h := one_le_density_mul_pow hn hD hr hDr (hδ D hD)
  have hc0 : 0 ≤ (1 / δ) ^ (1 / (n : ℝ)) := by positivity
  have hcn : ((1 / δ) ^ (1 / (n : ℝ))) ^ n = 1 / δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
      Real.rpow_one]
  have : ((1 / δ) ^ (1 / (n : ℝ))) ^ n ≤ r ^ n := by
    rw [hcn, div_le_iff₀ hδ0]; linarith
  exact (pow_le_pow_iff_left₀ hc0 hr.le hn.ne').1 this

end HilbertRenormingPackingConstant
