import Conjectures.PathPairMainErrors

/-! For the first list estimate the independent samples pay for a union
over all ordered terminal pairs. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

variable (h : Scale n u σ δ t κ) (c : Counts n b r J Q u σ)
include h c

theorem slack : 100 ≤ Price.ν δ*δ*r := by
  have p := h.loss
  exact h.budget.trans (mul_le_mul_of_nonneg_left (list_min h c)
    (by unfold Price.ν; positivity))

theorem entropy : log n + r*log 2 + Price.ν δ*r ≤ Price.ν δ*δ*r*r := by
  have pu := h.pu
  have rlow := list_min h c
  have pr : 0 < (r:ℝ) := pu.trans_le rlow
  have νsmall : Price.ν δ ≤ 1 := by unfold Price.ν; nlinarith [h.loss,h.unit]
  have logsmall : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have le : log n*u ≤ (r:ℝ)*r := by
    calc
      _ ≤ r*u^12*u^8*u := by
        gcongr
        exact h.bits.trans (mul_le_mul_of_nonneg_right c.list (by positivity))
      _ = r*u^21 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (long_list h c) pr.le
  apply le_of_mul_le_mul_right _ pu
  linarith only [le,mul_le_mul_of_nonneg_right h.budget (mul_nonneg pr.le pr.le),
    mul_le_mul_of_nonneg_right logsmall (mul_nonneg pr.le pu.le),
    mul_le_mul_of_nonneg_right νsmall (mul_nonneg pr.le pu.le),
    mul_le_mul_of_nonneg_left rlow pr.le,mul_nonneg pr.le pr.le]

theorem row : (n:ℝ)*2^r * exp (-(Price.ν δ)*δ*r*r) ≤ exp (-(Price.ν δ)*r) := by
  have pn := h.pos
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_exp,
    log_mul (by positivity) (by positivity),log_pow]
  linarith only [entropy h c]

theorem grid : log ((b:ℝ)^2+1) ≤ u^2 := by
  have pu := h.pu
  have fit : (b:ℝ)^2+1 ≤ u^17 := by
    have bound := pow_le_pow_left₀ (Nat.cast_nonneg b) c.top 2
    have wide := mul_le_mul_of_nonneg_right h.large (show 0 ≤ u^16 by positivity)
    linarith only [bound,wide,one_le_pow₀ h.one (n:=16)]
  refine (log_le_log (by positivity) fit).trans ?_
  rw [log_pow]
  push_cast
  linarith only [log_le_self pu.le,mul_le_mul_of_nonneg_right h.large pu.le,pu]

end
end PathPair.Tuning
