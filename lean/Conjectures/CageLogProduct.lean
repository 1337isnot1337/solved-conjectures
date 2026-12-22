import Conjectures.CageLogResult

/-! Taking the logarithm of the product over just the nonzero values. -/
namespace MooreGap.Cage.Log
open Roots Finset Real
noncomputable section

theorem log_lower {z : ℝ} (hz : 2 ≤ z) : 2/3 ≤ log z := by
  linarith [log_two_gt_d9, log_le_log (by norm_num : (0:ℝ) < 2) hz]

theorem product {V : Type} [Fintype V] {z : ℝ} (hz : 2 ≤ z) (y : V → ℝ)
    (h : 1 ≤ ∏ v ∈ univ.filter (fun v => y v ≠ 0), |z^128 * y v|) :
    0 ≤ (Fintype.card V:ℝ) * (128*log z) + ∑ v, log |y v| := by
  have zp : 0 < z := by linarith
  have nz : ∀ v ∈ univ.filter (fun v => y v ≠ 0), |z^128 * y v| ≠ 0 :=
    fun v hv => abs_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ zp.ne') (mem_filter.mp hv).2)
  have h' := log_nonneg h
  rw [log_prod nz,sum_filter] at h'
  have hi : (∑ v, if y v ≠ 0 then log |z^128 * y v| else 0) ≤
      ∑ v, (128*log z + log |y v|) := by
    apply sum_le_sum
    intro v _
    by_cases hy : y v ≠ 0
    · rw [ite_eq_left hy, abs_mul,abs_of_pos (by positivity : 0 < z^128),
        log_mul (by positivity) (abs_ne_zero.mpr hy),log_pow]
      norm_num
    · rw [ite_eq_right hy,not_ne_iff.mp hy,abs_zero,log_zero]
      linarith [log_lower hz]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hi
  exact h'.trans hi

end
end MooreGap.Cage.Log
