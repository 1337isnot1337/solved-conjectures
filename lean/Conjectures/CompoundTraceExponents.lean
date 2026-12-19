import Conjectures.CompoundTraceGrid

namespace CompoundTrace
open Finset
noncomputable section

variable {n b t N : ℕ} {s y r : ℝ}

theorem ratio_bound (ht : 0 < t) : ratio t ^ t ≤ 2 ^ 2 := by
  have h : ratio t ≤ Real.exp (1/t) := by
    rw [ratio,add_comm]
    exact Real.add_one_le_exp _
  have h2 : Real.exp (1/2) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  refine (pow_le_pow_left₀ (ratio_pos t).le h t).trans ?_
  rw [← Real.exp_nat_mul,one_div,mul_inv_cancel₀ (by positivity : (t:ℝ) ≠ 0),
    show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add,sq]
  exact mul_self_le_mul_self (Real.exp_pos _).le h2

theorem rate_bound {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) (ht : 16 * (n:ℝ) ≤ t * ε) :
    (2:ℝ) ^ (4*n) ≤ (1+ε/2) ^ t := by
  have hl : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hu : Real.exp (ε/4) ≤ 1+ε/2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - ε/4)]
    nlinarith
  refine (pow_le_pow_left₀ (by norm_num) hl (4*n)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hu t)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith

theorem budget_error (hn : 0 < n) (ht : 0 < t) :
    2 * (2:ℝ)^n * (ratio t ^ n)^t ≤ 2 ^ (4*n) := by
  rw [← pow_mul,mul_comm n t,pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_pos (ratio_pos t) t).le (ratio_bound ht) n)
    (by positivity : 0 ≤ 2 * (2:ℝ)^n)).trans ?_
  rw [← pow_mul,← pow_succ',← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end
end CompoundTrace
