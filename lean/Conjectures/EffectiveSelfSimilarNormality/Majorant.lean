import Conjectures.PisotRajchmanNormality.Phase
import Conjectures.EffectiveSelfSimilarNormality.Spread
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Trigonometric majorants of arcs

The majorant is the average of the Fejér kernel over a slightly longer arc, plus a constant.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

@[simp] lemma ex_zero : ex 0 = 1 := by
  have := ex_int 0
  rwa [Int.cast_zero] at this

lemma integral_ex_int {h : ℤ} (hh : h ≠ 0) (α β : ℝ) :
    ∫ y in α..β, ex (h * y) = (ex (h * β) - ex (h * α)) / (2 * Real.pi * Complex.I * h) := by
  have hc : (2 * Real.pi * Complex.I * h : ℂ) ≠ 0 := by
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp_all
  have e : ∀ y : ℝ, ex (h * y) = Complex.exp (2 * Real.pi * Complex.I * h * y) := fun y => by
    unfold ex; congr 1; push_cast; ring
  simp only [e]
  exact integral_exp_mul_complex hc

lemma norm_integral_ex_le {h : ℤ} (hh : h ≠ 0) (α β : ℝ) :
    ‖∫ y in α..β, ex (h * y)‖ ≤ 1 / |(h : ℝ)| := by
  have h0 : 0 < |(h : ℝ)| := abs_pos.2 (by exact_mod_cast hh)
  rw [integral_ex_int hh, norm_div]
  have h1 : ‖(2 * Real.pi * Complex.I * h : ℂ)‖ = 2 * Real.pi * |(h : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_two,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one, Complex.norm_intCast]
  have h2 : ‖ex (h * β) - ex (h * α)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_ex, norm_ex]; norm_num)
  rw [h1, div_le_div_iff₀ (by positivity) h0, one_mul]
  have := Real.pi_gt_three
  calc _ ≤ 2 * |(h : ℝ)| := by gcongr
    _ ≤ _ := by gcongr; linarith

/-- The Fejér kernel. -/
noncomputable def fejer (H : ℕ) (x : ℝ) : ℝ := (H : ℝ)⁻¹ * ‖∑ j ∈ range H, ex (j * x)‖ ^ 2

lemma fejer_nonneg (H : ℕ) (x : ℝ) : 0 ≤ fejer H x := by unfold fejer; positivity

lemma continuous_fejer (H : ℕ) : Continuous (fejer H) := by
  unfold fejer
  exact ((continuous_finsetSum _ fun j _ =>
    continuous_ex.comp (continuous_const_mul _)).norm.pow 2).const_mul _

lemma fejer_eq (H : ℕ) (x : ℝ) : (fejer H x : ℂ)
    = (H : ℂ)⁻¹ * ∑ z ∈ range H ×ˢ range H, ex (((z.1 - z.2 : ℤ) : ℝ) * x) := by
  unfold fejer
  push_cast
  rw [← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [← ex_neg, ← ex_add]; congr 1; push_cast; ring

lemma fejer_add_int (H : ℕ) (x : ℝ) (k : ℤ) : fejer H (x + k) = fejer H x := by
  have h : (fejer H (x + k) : ℂ) = fejer H x := by
    rw [fejer_eq, fejer_eq]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [mul_add, show ((z.1 - z.2 : ℤ) : ℝ) * (k : ℝ) = (((z.1 - z.2) * k : ℤ) : ℝ) by push_cast; ring,
      ex_add_int]
  exact_mod_cast h

lemma integral_fejer {H : ℕ} (hH : 0 < H) : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), fejer H x = 1 := by
  have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have h : ((∫ x in (-(1 / 2 : ℝ))..(1 / 2), fejer H x : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [fejer_eq]
    have hi : ∀ z ∈ range H ×ˢ range H, IntervalIntegrable
        (fun x : ℝ => ex (((z.1 - z.2 : ℤ) : ℝ) * x)) volume (-(1 / 2)) (1 / 2) := fun z _ =>
      (continuous_ex.comp (continuous_const_mul _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hi]
    have e : ∀ z ∈ range H ×ˢ range H, ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ex (((z.1 - z.2 : ℤ) : ℝ) * x)
        = if z.1 = z.2 then 1 else 0 := by
      intro z _
      by_cases hz : z.1 = z.2
      · simp only [hz, sub_self, Int.cast_zero, zero_mul, ex_zero, ite_true]
        rw [intervalIntegral.integral_const]; norm_num
      · rw [ite_eq_right hz, integral_ex_int (by omega)]
        have h1 : ex (((z.1 - z.2 : ℤ) : ℝ) * (1 / 2)) = ex (((z.1 - z.2 : ℤ) : ℝ) * -(1 / 2)) := by
          rw [← ex_add_int (((z.1 - z.2 : ℤ) : ℝ) * -(1 / 2)) (z.1 - z.2)]; congr 1; ring
        rw [h1, sub_self, zero_div]
    rw [sum_congr rfl e, sum_product]
    simp only [sum_ite_eq, mem_range]
    rw [sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)]
    simp [hH']
  exact_mod_cast h

lemma fejer_le {H : ℕ} (hH : 0 < H) {δ x : ℝ} (hδ : 0 < δ) (h1 : δ ≤ |x|) (h2 : |x| ≤ 1 / 2) :
    fejer H x ≤ 1 / (4 * H * δ ^ 2) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hsin : 4 * |x| ≤ ‖ex x - 1‖ := by
    have e1 : ex x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
      rw [ex_eq, mul_comm]
    rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have e2 : 2 * Real.pi * x / 2 = Real.pi * x := by ring
    rw [e2, Real.norm_eq_abs]
    have h3 : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
      rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
        rw [h] at h2; nlinarith [Real.pi_pos]
      · rw [mul_neg, Real.sin_neg]
        refine abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
        · nlinarith [Real.pi_pos]
        · rw [h] at h2; nlinarith [Real.pi_pos]
    rw [h3]
    have h4 := Real.mul_le_sin (x := Real.pi * |x|) (by positivity) (by nlinarith [Real.pi_pos])
    have h5 : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp
    linarith
  have hx0 : 0 < |x| := hδ.trans_le h1
  have hgeo : ‖∑ j ∈ range H, ex (j * x)‖ * (4 * |x|) ≤ 2 := by
    have e1 : (∑ j ∈ range H, ex (j * x)) * (ex x - 1) = ex (H * x) - 1 := by
      have e2 : ∀ j : ℕ, ex (j * x) = ex x ^ j := fun j => by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, ← ih, ← ex_add]; congr 1; push_cast; ring
      simp only [e2]; exact geom_sum_mul _ _
    calc _ ≤ ‖∑ j ∈ range H, ex (j * x)‖ * ‖ex x - 1‖ := by gcongr
      _ = ‖ex (H * x) - 1‖ := by rw [← norm_mul, e1]
      _ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_ex, norm_one]; norm_num)
  have h6 : ‖∑ j ∈ range H, ex (j * x)‖ ≤ 1 / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    have : ‖∑ j ∈ range H, ex (j * x)‖ * (4 * δ) ≤ ‖∑ j ∈ range H, ex (j * x)‖ * (4 * |x|) := by gcongr
    linarith
  unfold fejer
  calc _ ≤ (H : ℝ)⁻¹ * (1 / (2 * δ)) ^ 2 := by gcongr
    _ = _ := by field_simp; norm_num

lemma le_integral_fejer {H : ℕ} (hH : 0 < H) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - 1 / (4 * H * δ ^ 2) ≤ ∫ x in (-δ)..δ, fejer H x := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fejer H) volume a b := fun a b =>
    (continuous_fejer H).intervalIntegrable a b
  have h1 := integral_fejer hH
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-δ)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-δ) δ) (hi _ _)] at h1
  have hη : 0 ≤ 1 / (4 * H * δ ^ 2) := by positivity
  have h2 : ∫ x in (-(1 / 2 : ℝ))..(-δ), fejer H x ≤ (1 / 2) * (1 / (4 * H * δ ^ 2)) := by
    refine (intervalIntegral.integral_mono_on (by linarith) (hi _ _)
      (continuous_const.intervalIntegrable _ _) fun x hx =>
        fejer_le hH hδ (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
          (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1])).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    gcongr; linarith
  have h3 : ∫ x in δ..(1 / 2 : ℝ), fejer H x ≤ (1 / 2) * (1 / (4 * H * δ ^ 2)) := by
    refine (intervalIntegral.integral_mono_on (by linarith) (hi _ _)
      (continuous_const.intervalIntegrable _ _) fun x hx =>
        fejer_le hH hδ (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1)
          (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    gcongr; linarith
  linarith

/-- The coefficients of the majorant, indexed by pairs. -/
noncomputable def majCoef (H : ℕ) (α β η : ℝ) (z : ℕ × ℕ) : ℂ :=
  (H : ℂ)⁻¹ * ((∫ y in α..β, ex ((z.2 - z.1 : ℤ) * y)) + if z.1 = z.2 then (η : ℂ) else 0)

/-- The sum of the majorant. -/
lemma maj_eq {H : ℕ} (hH : 0 < H) (α β η x : ℝ) :
    (((∫ y in α..β, fejer H (x - y)) + η : ℝ) : ℂ)
      = ∑ z ∈ range H ×ˢ range H, majCoef H α β η z * ex (((z.1 - z.2 : ℤ) : ℝ) * x) := by
  have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hi : ∀ z ∈ range H ×ˢ range H, IntervalIntegrable
      (fun y : ℝ => ex (((z.1 - z.2 : ℤ) : ℝ) * (x - y))) volume α β := fun z _ =>
    (continuous_ex.comp ((continuous_const_mul _).comp
      (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [Complex.ofReal_add, ← intervalIntegral.integral_ofReal]
  simp only [fejer_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hi]
  have e1 : ∀ z : ℕ × ℕ, majCoef H α β η z * ex (((z.1 - z.2 : ℤ) : ℝ) * x)
      = (H : ℂ)⁻¹ * (∫ y in α..β, ex (((z.1 - z.2 : ℤ) : ℝ) * (x - y)))
        + (H : ℂ)⁻¹ * if z.1 = z.2 then (η : ℂ) else 0 := by
    intro z
    unfold majCoef
    rw [mul_add, add_mul, mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    · congr 2
      funext y
      simp only [← ex_add]; congr 1; push_cast; ring
    · by_cases hz : z.1 = z.2
      · simp [hz]
      · simp [hz]
  rw [sum_congr rfl fun z _ => e1 z, sum_add_distrib, ← mul_sum, ← mul_sum]
  congr 1
  rw [sum_product]
  simp only [sum_ite_eq, mem_range]
  rw [sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- The constant term. -/
lemma sum_majCoef_diag {H : ℕ} (hH : 0 < H) (α β η : ℝ) :
    ∑ z ∈ range H ×ˢ range H with ((z.1 - z.2 : ℤ)) = 0, majCoef H α β η z = ((β - α + η : ℝ) : ℂ) := by
  have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  rw [sum_filter]
  have e : ∀ z : ℕ × ℕ, (if (z.1 - z.2 : ℤ) = 0 then majCoef H α β η z else 0)
      = if z.1 = z.2 then (H : ℂ)⁻¹ * ((β - α + η : ℝ) : ℂ) else 0 := by
    intro z
    by_cases hz : z.1 = z.2
    · rw [ite_eq_left (by omega), ite_eq_left hz]
      simp [majCoef, hz, intervalIntegral.integral_const]
    · rw [ite_eq_right (by omega), ite_eq_right hz]
  rw [sum_congr rfl fun z _ => e z, sum_product]
  simp only [sum_ite_eq, mem_range]
  rw [sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- The absolute sum of the coefficients grows logarithmically. -/
lemma sum_norm_majCoef_le {H : ℕ} (hH : 0 < H) {α β η : ℝ} (hαβ : α ≤ β) (hη : 0 ≤ η)
    (hS : β - α + η ≤ 4) :
    ∑ z ∈ range H ×ˢ range H, ‖majCoef H α β η z‖ ≤ 6 * (1 + Real.log H) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hlog : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  have hharm : ∑ i ∈ range H, ((i + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log H := by
    have := harmonic_le_one_add_log H
    rw [harmonic] at this; push_cast at this ⊢; exact this
  have hbd : ∀ z : ℕ × ℕ, ‖majCoef H α β η z‖
      ≤ (H : ℝ)⁻¹ * ((if z.1 = z.2 then 4 else 0)
        + ((if z.1 < z.2 then ((z.2 - z.1 : ℕ) : ℝ)⁻¹ else 0)
          + if z.2 < z.1 then ((z.1 - z.2 : ℕ) : ℝ)⁻¹ else 0)) := by
    intro z
    unfold majCoef
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    rcases lt_trichotomy z.1 z.2 with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.not_gt, add_zero, zero_add, add_zero]
      refine (norm_integral_ex_le (by omega) _ _).trans (le_of_eq ?_)
      rw [one_div, Nat.cast_sub h.le]; push_cast
      rw [abs_of_pos (by rw [sub_pos]; exact_mod_cast h)]
    · simp only [h, sub_self, Int.cast_zero, zero_mul, ex_zero, ite_true, lt_irrefl, ite_false]
      rw [intervalIntegral.integral_const]
      have : ((β - α) • (1 : ℂ) + η) = ((β - α + η : ℝ) : ℂ) := by simp
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · rw [ite_eq_right h.ne', ite_eq_right h.ne', ite_eq_right h.not_gt, ite_eq_left h, add_zero, zero_add, zero_add]
      refine (norm_integral_ex_le (by omega) _ _).trans (le_of_eq ?_)
      rw [one_div, Nat.cast_sub h.le]; push_cast
      rw [abs_sub_comm, abs_of_pos (by rw [sub_pos]; exact_mod_cast h)]
  have hhalf : ∀ j < H, ∑ k ∈ range H, (if j < k then ((k - j : ℕ) : ℝ)⁻¹ else 0) ≤ 1 + Real.log H := by
    intro j _
    refine le_trans ?_ hharm
    rw [← sum_filter]
    calc _ = ∑ i ∈ {k ∈ range H | j < k}.image (fun k => k - j - 1), ((i + 1 : ℕ) : ℝ)⁻¹ := by
          rw [sum_image]
          · refine sum_congr rfl fun k hk => ?_
            have := (mem_filter.1 hk).2
            congr 2; omega
          · intro k hk k' hk' h
            have := (mem_filter.1 hk).2; have := (mem_filter.1 hk').2
            simp only at h; omega
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro i hi
          obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
          have := mem_range.1 (mem_filter.1 hk).1
          exact mem_range.2 (by omega)
  calc _ ≤ ∑ z ∈ range H ×ˢ range H, (H : ℝ)⁻¹ * ((if z.1 = z.2 then 4 else 0)
        + ((if z.1 < z.2 then ((z.2 - z.1 : ℕ) : ℝ)⁻¹ else 0)
          + if z.2 < z.1 then ((z.1 - z.2 : ℕ) : ℝ)⁻¹ else 0)) := sum_le_sum fun z _ => hbd z
    _ = (H : ℝ)⁻¹ * (H * 4 + (∑ j ∈ range H, ∑ k ∈ range H, (if j < k then ((k - j : ℕ) : ℝ)⁻¹ else 0)
        + ∑ k ∈ range H, ∑ j ∈ range H, (if k < j then ((j - k : ℕ) : ℝ)⁻¹ else 0))) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_product, sum_product, sum_product_right]
        congr 2
        simp only [sum_ite_eq, mem_range]
        rw [sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)]; simp
    _ ≤ (H : ℝ)⁻¹ * (H * 4 + (H * (1 + Real.log H) + H * (1 + Real.log H))) := by
        have h1 : ∑ j ∈ range H, ∑ k ∈ range H, (if j < k then ((k - j : ℕ) : ℝ)⁻¹ else 0)
            ≤ H * (1 + Real.log H) :=
          (sum_le_sum fun j hj => hhalf j (mem_range.1 hj)).trans (by simp [mul_add])
        gcongr
    _ = 4 + 2 * (1 + Real.log H) := by field_simp; ring
    _ ≤ _ := by linarith

/-- The majorant is at least one on the arc. -/
lemma one_le_maj {H : ℕ} (hH : 0 < H) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {a b x : ℝ} {k : ℤ}
    (h1 : a ≤ x + k) (h2 : x + k ≤ b) :
    1 ≤ (∫ y in (a - δ)..(b + δ), fejer H (x - y)) + 1 / (4 * H * δ ^ 2) := by
  have h3 := le_integral_fejer hH hδ hδ1
  have h4 : ∫ y in (x + k - δ)..(x + k + δ), fejer H (x + k - y) = ∫ u in (-δ)..δ, fejer H u := by
    rw [intervalIntegral.integral_comp_sub_left (fejer H) (x + k)]; congr 1 <;> ring
  have h5 : ∀ y, fejer H (x + k - y) = fejer H (x - y) := fun y => by
    rw [show x + k - y = x - y + k by ring, fejer_add_int]
  simp only [h5] at h4
  have h6 : ∫ y in (x + k - δ)..(x + k + δ), fejer H (x - y)
      ≤ ∫ y in (a - δ)..(b + δ), fejer H (x - y) :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun y => fejer_nonneg _ _)
      (((continuous_fejer H).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  linarith

lemma maj_nonneg {H : ℕ} {α β η : ℝ} (hαβ : α ≤ β) (hη : 0 ≤ η) (x : ℝ) :
    0 ≤ (∫ y in α..β, fejer H (x - y)) + η :=
  add_nonneg (intervalIntegral.integral_nonneg hαβ fun _ _ => fejer_nonneg _ _) hη

end EffectiveSelfSimilarNormality
