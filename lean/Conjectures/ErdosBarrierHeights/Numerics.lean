import Conjectures.ErdosBarrierHeights.Exponents
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The exponents for the divisor function

For `b = 2` the exponents satisfy `κ ≈ 2.988206` and `β ≈ 0.451245`, each to within `10⁻⁶`.
-/

namespace ErdosBarrierHeights

/-- A tangent inequality for `x log x`. -/
theorem mul_log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * Real.log y + (Real.log y + 1) * (x - y) ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h hx.le
  have h2 : x * (y / x - 1) = y - x := by field_simp
  rw [h2] at h1
  linarith

theorem alphaRoot_bracket {b u v : ℝ} (hb : 1 < b) (hbv : b ≤ v) (hu0 : 0 < u)
    (hu : u * Real.log u - u + 1 < u * Real.log b) (hv : v * Real.log b < v * Real.log v - v + 1) :
    u < alphaRoot b ∧ alphaRoot b < v := by
  obtain ⟨h1, h2⟩ := alphaRoot_spec hb
  have hb0 : 0 < b := by linarith
  have hα : 0 < alphaRoot b := by linarith
  constructor
  · by_contra h
    have h3 := mul_log_tangent hu0 hα
    have h4 := Real.log_le_log hb0 h1.le
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 (not_lt.1 h))]
  · by_contra h
    have h3 := mul_log_tangent hα (hb0.trans_le hbv)
    have h4 := Real.log_le_log hb0 hbv
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 (not_lt.1 h))]

theorem alphaRoot_two_bounds : 4.31107 < alphaRoot 2 ∧ alphaRoot 2 < 4.311071 := by
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have hlog : ∀ u : ℝ, 4 < u → u < 8 → Real.log u = 2 * Real.log 2 +
      2 * (1 / 2 * Real.log ((1 + (u - 4) / (u + 4)) / (1 - (u - 4) / (u + 4)))) := by
    intro u h1 h2
    have e : (1 + (u - 4) / (u + 4)) / (1 - (u - 4) / (u + 4)) = u / 4 := by
      have : u + 4 ≠ 0 := by linarith
      have : u + 4 - (u - 4) ≠ 0 := by ring_nf; norm_num
      field_simp; ring
    rw [e, Real.log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  refine alphaRoot_bracket (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := Real.log_div_le_sum_range_add (x := (4.31107 - 4) / (4.31107 + 4)) (by norm_num)
      (by norm_num) 3
    rw [hlog 4.31107 (by norm_num) (by norm_num)]
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  · have h := Real.sum_range_le_log_div (x := (4.311071 - 4) / (4.311071 + 4)) (by norm_num)
      (by norm_num) 3
    rw [hlog 4.311071 (by norm_num) (by norm_num)]
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith

/-- The printed value `κ ≈ 2.988206` for the divisor function. -/
theorem kappa_two_approx : |kappa 2 - 2.988206| ≤ 1e-6 := by
  obtain ⟨h1, h2⟩ := alphaRoot_two_bounds
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3 : (4.31107 : ℝ) * 0.6931471803 ≤ kappa 2 := by unfold kappa; gcongr
  have h4 : kappa 2 ≤ (4.311071 : ℝ) * 0.6931471808 := by unfold kappa; gcongr
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-- The printed value `β ≈ 0.451245` for the divisor function. -/
theorem betaExp_two_approx : |betaExp 2 - 0.451245| ≤ 1e-6 := by
  obtain ⟨h1, h2⟩ := alphaRoot_two_bounds
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3 : (4.31107 : ℝ) * 0.6931471803 ≤ kappa 2 := by unfold kappa; gcongr
  have h4 : kappa 2 ≤ (4.311071 : ℝ) * 0.6931471808 := by unfold kappa; gcongr
  have h5 := alpha_sub_one (b := 2) (by norm_num)
  have h6 : 0 < tailExp 2 - 1 := by linarith [one_lt_tailExp (b := 2) (by norm_num)]
  have h7 : betaExp 2 = kappa 2 / (2 * (alphaRoot 2 - 1)) := by
    have h8 := kappa_pos (b := 2) (by norm_num)
    unfold betaExp
    rw [h5]; field_simp
  have h9 : 0 < 2 * (alphaRoot 2 - 1) := by linarith
  rw [h7, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h9]; norm_num at *; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h9]; norm_num at *; linarith

end ErdosBarrierHeights
