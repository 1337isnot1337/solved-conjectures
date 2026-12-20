import Conjectures.PCFScaleDefs

/-! Sufficient logarithmic conditions on the reciprocal activation rate. -/

namespace PCF
open Real Filter

namespace Parameters

structure Size (α : ℝ) : Prop where
  pos : 0 < α
  small : α ≤ 1/10000
  large : 2*log 1000 ≤ -log α
  error : -(10240*α*log α) ≤ log 2

theorem Size.short {α : ℝ} (h : Size α) :
    10*α*(log 1000 - 3*log α) ≤ -(log α)/100 := by
  have pos : 0 ≤ log 1000 := log_nonneg (by norm_num)
  have p : 0 ≤ log 1000 - 3*log α := by linarith [h.large]
  nlinarith only [pos,h.large,mul_le_mul_of_nonneg_right h.small p]

theorem block_margin : log 30 + log 20 + log 2 ≤ log 10000 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  exact log_le_log (by norm_num) (by norm_num)

theorem flexible_margin : log 30 + log 4 ≤ log 1000 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  exact log_le_log (by norm_num) (by norm_num)

end Parameters
end PCF
