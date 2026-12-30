import Conjectures.FinelyOpenFinitePaths.Superharmonic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Convex combinations in a Hilbert space, and functions along Lipschitz curves
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal

namespace FinelyOpenFinitePaths

/-- A bounded sequence in an inner product space has convex combinations of its tails that converge
as fast as a geometric series. -/
lemma exists_tail_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (F : ℕ → H)
    (K : ℝ) (hF : ∀ k, ‖F k‖ ≤ K) :
    ∃ c : ℕ → H, (∀ j, c j ∈ convexHull ℝ (F '' Ici j)) ∧
      ∀ j, ‖c (j + 1) - c j‖ ≤ (1 / 2) ^ j := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hF 0)
  set C : ℕ → Set H := fun j => convexHull ℝ (F '' Ici j) with hC
  have hCne : ∀ j, (C j).Nonempty := fun j =>
    ⟨F j, subset_convexHull ℝ _ (mem_image_of_mem F (mem_Ici.2 le_rfl))⟩
  have hCmono : ∀ {i j}, i ≤ j → C j ⊆ C i := fun h =>
    convexHull_mono (image_mono (Ici_subset_Ici.2 h))
  have hbdd : ∀ j, BddBelow (norm '' C j) := fun j => ⟨0, by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg y⟩
  set d : ℕ → ℝ := fun j => sInf (norm '' C j) with hd
  have hdle : ∀ j, ∀ y ∈ C j, d j ≤ ‖y‖ := fun j y hy => csInf_le (hbdd j) (mem_image_of_mem _ hy)
  have hd0 : ∀ j, 0 ≤ d j := fun j =>
    le_csInf ((hCne j).image _) (by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg y)
  have hdmono : Monotone d := fun i j h =>
    csInf_le_csInf (hbdd i) ((hCne j).image _) (image_mono (hCmono h))
  have hdK : ∀ j, d j ≤ K := fun j =>
    (hdle j (F j) (subset_convexHull ℝ _ (mem_image_of_mem F (mem_Ici.2 le_rfl)))).trans (hF j)
  have hdb : BddAbove (range d) := ⟨K, by rintro _ ⟨j, rfl⟩; exact hdK j⟩
  set D := ⨆ j, d j with hD
  have hdD : ∀ j, d j ≤ D := le_ciSup hdb
  have hDK : D ≤ K := ciSup_le hdK
  have hD0 : 0 ≤ D := (hd0 0).trans (hdD 0)
  have hlim : Tendsto d atTop (𝓝 D) := tendsto_atTop_ciSup hdmono hdb
  let η : ℕ → ℝ := fun j => (1 / 2) ^ (2 * j) / (16 * (K + 1))
  have hη : ∀ j, 0 < η j := fun j => by positivity
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually' (P := fun j N => D - η j < d N) fun j => by
    exact eventually_atTop.1 (hlim.eventually_const_lt (by linarith [hη j]))
  have hch : ∀ j, ∃ y ∈ C (φ j), ‖y‖ < d (φ j) + η j := fun j => by
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_csInf_lt ((hCne (φ j)).image norm)
      (show sInf (norm '' C (φ j)) < d (φ j) + η j by linarith [hη j])
    exact ⟨y, hy, h⟩
  choose c hcC hc using hch
  refine ⟨c, fun j => hCmono (hφ.id_le j) (hcC j), fun j => ?_⟩
  have h1 : c (j + 1) ∈ C (φ j) := hCmono (hφ.monotone (Nat.le_succ j)) (hcC (j + 1))
  have hmid : (1 / 2 : ℝ) • c (j + 1) + (1 / 2 : ℝ) • c j ∈ C (φ j) :=
    convex_convexHull ℝ _ h1 (hcC j) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hdle _ _ hmid
  have h3 : ‖c (j + 1) + c j‖ = 2 * ‖(1 / 2 : ℝ) • c (j + 1) + (1 / 2 : ℝ) • c j‖ := by
    rw [← smul_add, norm_smul]; norm_num; ring
  have hpar := parallelogram_law_with_norm ℝ (c (j + 1)) (c j)
  have hηle : η (j + 1) ≤ η j := by
    simp only [η]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h4 : ‖c (j + 1)‖ ≤ D + η j := by linarith [hc (j + 1), hdD (φ (j + 1))]
  have h5 : ‖c j‖ ≤ D + η j := by linarith [hc j, hdD (φ j)]
  have h6 : D - η j ≤ ‖(1 / 2 : ℝ) • c (j + 1) + (1 / 2 : ℝ) • c j‖ := (hφ' j).le.trans h2
  have hη1 : η j * (16 * (K + 1)) = (1 / 2) ^ (2 * j) := by simp only [η]; field_simp
  have h7 : ‖c (j + 1) - c j‖ ^ 2 ≤ ((1 / 2) ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm j 2, ← hη1]
    set m := ‖(1 / 2 : ℝ) • c (j + 1) + (1 / 2 : ℝ) • c j‖
    have hm0 : 0 ≤ m := norm_nonneg _
    have e1 : ‖c (j + 1)‖ ^ 2 ≤ (D + η j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have e2 : ‖c j‖ ^ 2 ≤ (D + η j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have e3 : D ^ 2 - 2 * D * η j ≤ m ^ 2 := by
      have : 0 ≤ (m - D) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h6 hD0]
    have hη2 : η j ≤ 1 := by
      simp only [η]
      rw [div_le_one (by positivity)]
      have : (1 / 2 : ℝ) ^ (2 * j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [h3] at hpar
    have : D * η j ≤ K * η j := mul_le_mul_of_nonneg_right hDK (hη j).le
    nlinarith [hη j, mul_le_mul_of_nonneg_left hη2 (hη j).le]
  exact le_of_sq_le_sq h7 (by positivity)

variable {n : ℕ}

/-- The increment of a function along a Lipschitz curve is at most the integral of the length of
its gradient. -/
lemma sub_le_integral_gradient {W : Eu n → ℝ} {G : Eu n → Eu n} {O : Set (Eu n)}
    (hW : ∀ y ∈ O, HasGradientAt W (G y) y) (hG : Continuous G) {α : ℝ → Eu n} {L : ℝ≥0}
    (hα : LipschitzWith L α) {a b : ℝ} (hab : a ≤ b) (hO : ∀ s ∈ Icc a b, α s ∈ O) :
    W (α b) - W (α a) ≤ L * ∫ s in a..b, ‖G (α s)‖ := by
  have hc : Continuous fun s => ‖G (α s)‖ := (hG.comp hα.continuous).norm
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun s => W (α s)) (a := a)
    (b := b) (B := fun s => W (α a) + L * ∫ s in a..s, ‖G (α s)‖) (B' := fun s => L * ‖G (α s)‖)
    (fun s hs => ((hW _ (hO s hs)).continuousAt.comp hα.continuous.continuousAt).continuousWithinAt)
    (by simp) (by
      refine Continuous.continuousOn (continuous_const.add (continuous_const.mul ?_))
      exact intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) a)
    (fun s _ => (((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul
        (L : ℝ)).const_add _).hasDerivWithinAt) ?_ (right_mem_Icc.2 hab)
  · linarith
  intro s hs r hr
  have hsI : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
  have hd := (hW _ (hO s hsI)).hasFDerivAt
  obtain ⟨e, he, hre⟩ : ∃ e : ℝ, 0 < e ∧ (‖G (α s)‖ + e) * L < r := by
    refine ⟨(r - L * ‖G (α s)‖) / (2 * (L + 1)), div_pos (by linarith) (by positivity), ?_⟩
    have h1 : (r - L * ‖G (α s)‖) / (2 * (L + 1)) * L < r - L * ‖G (α s)‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [L.coe_nonneg]
    linarith [mul_comm (‖G (α s)‖) (L : ℝ)]
  have h2 := (hd.isLittleO.def he)
  have h3 := (hα.continuous.tendsto s).eventually h2
  refine Eventually.frequently ?_
  filter_upwards [h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzs
  have hzs : 0 < z - s := sub_pos.2 hzs
  rw [slope_def_field, div_lt_iff₀ hzs]
  have h4 : ‖α z - α s‖ ≤ L * (z - s) := by
    have := hα.dist_le_mul z s
    rwa [dist_eq_norm, Real.dist_eq, abs_of_pos hzs] at this
  have h5 : W (α z) - W (α s) ≤ (‖G (α s)‖ + e) * ‖α z - α s‖ := by
    have h6 := (le_abs_self _).trans hz
    have h7 := real_inner_le_norm (G (α s)) (α z - α s)
    simp only [InnerProductSpace.toDual_apply_apply] at h6
    linarith
  calc _ ≤ (‖G (α s)‖ + e) * (L * (z - s)) :=
        h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ < r * (z - s) := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hre hzs

end FinelyOpenFinitePaths
