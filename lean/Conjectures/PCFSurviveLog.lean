import Conjectures.PCFSurviveTime

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {R q m r J Q i j : ℕ} {a α ε : ℝ}

theorem log_step {b c u v x : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (h : v/u = 1-x) (margin : c*(1+b*x) ≤ b) :
    exp (b*(log v - log u)) ≤ 1-c*x := by
  have hi : log v - log u ≤ -x := by
    rw [← log_div hv.ne' hu.ne']
    have e := log_le_sub_one_of_pos (div_pos hv hu)
    linarith
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hb)).trans ?_
  rw [mul_neg,exp_neg,inv_eq_one_div]
  have p : 0 < 1 + b*x := by positivity
  refine (one_div_le_one_div_of_le p (by linarith [add_one_le_exp (b*x)])).trans ?_
  rw [div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_right margin hx]

theorem Scale.log_step_estimate (z : Scale a α ε R q m r J) (hi : i < r)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (margin : c*(1+b*α) ≤ b) :
    exp (b*(log (remain R (i+1)) - log (remain R i))) ≤
      1-c*(1/R/remain R i) := by
  have u := z.pos.trans_le (z.remain_ge hi.le)
  apply log_step u (z.pos.trans_le (z.remain_ge hi)) hb (by positivity) _
  · exact (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (z.slice_step hi.le) hb) _) hc).trans margin
  rw [remain_step,sub_div,div_self u.ne']

end
end PCF
