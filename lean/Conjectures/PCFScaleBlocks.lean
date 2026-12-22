import Conjectures.PCFScaleLogs

/-! Both survival estimates retain a margin of thirty times ε.
The logarithmic cost from α is controlled before the schedule is rounded. -/

namespace PCF
open Real Filter

namespace Parameters

variable {α ε : ℝ}

theorem Size.blocks_end (h : Size α) (e : ε = α^1024) :
    30*ε ≤ exp ((1+10*α)*(log ε - log (1/10000))) * (1/20) := by
  have ha := h.pos
  have he : 0 < ε := e.symm ▸ pow_pos ha 1024
  have loge : log ε = 1024 * log α := by rw [e,log_pow]; norm_num
  have pos : 0 ≤ log 10000 := log_nonneg (by norm_num)
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) he.ne',log_mul (exp_pos _).ne' (by norm_num),log_exp,
      log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),log_one,loge]
  nlinarith only [h.error,block_margin,mul_nonneg ha.le pos]

theorem Size.flex_end (h : Size α) (e : ε = α^1024) :
    30*ε ≤ exp ((998/1000)*(log ε - log (α^3/1000))) *
      (exp ((1+10*α)*(log (α^3/1000) - log 1)) * (α/4)) := by
  have ha := h.pos
  have he : 0 < ε := e.symm ▸ pow_pos ha 1024
  have loge : log ε = 1024 * log α := by rw [e,log_pow]; norm_num
  have logm : log (α^3/1000) = 3*log α - log 1000 := by
    rw [log_div (by positivity) (by norm_num),log_pow]
    norm_num
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) he.ne',log_mul (exp_pos _).ne' (by positivity),log_exp,
      log_mul (exp_pos _).ne' (by positivity),log_exp,log_div ha.ne' (by norm_num),
      log_one,loge,logm]
  have pos : 0 ≤ log 1000 := log_nonneg (by norm_num)
  nlinarith only [h.short,h.large,flexible_margin,pos]

end Parameters
end PCF
