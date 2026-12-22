import Conjectures.MooreKernelCount

namespace MooreGap.Kernel
open Real
noncomputable section

theorem exp_small : exp (-4) ≤ 1/40 := by
  have h : 40 ≤ exp 4 := by
    calc
      (40:ℝ) ≤ (1/8 + 1)^32 := by norm_num
      _ ≤ exp (1/8)^32 := pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
      _ = exp 4 := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

theorem weight_large {M x : ℝ} {L : ℕ} (hm : 1 ≤ M) (hL : (2*M)^8 ≤ (L:ℝ))
    (hx : |x| ≤ M) (big : delta M ≤ |x|) : 1 - exp (-4) ≤ weight M L x := by
  have pos : 0 < M := by linarith
  have dp : 0 < delta M := by unfold delta; positivity
  have hi : 0 ≤ 1 - x^2/M^2 := sub_nonneg.mpr
    ((div_le_one (pow_pos pos _)).mpr (sq_le_sq.mpr (hx.trans (le_abs_self _))))
  have low : 4 ≤ (L:ℝ)*(x^2/M^2) := calc
    (4:ℝ) = (2*M)^8 * (delta M^2/M^2) := by unfold delta; field_simp; ring
    _ ≤ _ := mul_le_mul hL (div_le_div_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_pos dp]; exact big)) (sq_nonneg _)) (by positivity)
      (by positivity)
  unfold weight
  apply sub_le_sub_left
  calc
    _ ≤ exp (-(x^2/M^2)) ^ L := pow_le_pow_left₀ hi
      (by linarith only [add_one_le_exp (-(x^2/M^2))]) _
    _ ≤ _ := by rw [← exp_nat_mul]; exact exp_le_exp.mpr (by linarith only [low])

end
end MooreGap.Kernel
