import Conjectures.ABSSNumPower

namespace ABSS.Numeric
open Real Filter
noncomputable section

variable {d B p : ℝ} (h : Large d)
include h

theorem Large.stop : (1-d^(-0.125:ℝ))^⌈d^(0.14:ℝ)⌉₊ ≤ d^(-0.01:ℝ) := by
  have dp := h.pos
  have base : 1-d^(-0.125:ℝ) ≤ exp (-d^(-0.125:ℝ)) := by
    rw [sub_eq_add_neg,add_comm]
    exact add_one_le_exp _
  refine (pow_le_pow_left₀ (by linarith only [h.half]) base _).trans ?_
  rw [← exp_nat_mul,rpow_def_of_pos dp (-0.01),exp_le_exp]
  have grow : log d ≤ d^(0.14:ℝ)*d^(-0.125:ℝ) := by
    rw [← rpow_add dp]
    exact le_trans (by linarith only [h.log_lo]) (h.log_hi.trans (h.power (by norm_num)))
  have time := mul_le_mul_of_nonneg_right (Nat.le_ceil (d^(0.14:ℝ)))
    (show 0 ≤ d^(-0.125:ℝ) by positivity)
  linarith only [time,grow,h.log_lo]

theorem Large.stopping : ∃ T : ℕ, T ≤ ⌈d^(0.14:ℝ)⌉₊ ∧
    d^(-0.01:ℝ)/2 ≤ (1-d^(-0.125:ℝ))^T ∧ (1-d^(-0.125:ℝ))^T ≤ d^(-0.01:ℝ) := by
  classical
  let target (n : ℕ) := (1-d^(-0.125:ℝ))^n ≤ d^(-0.01:ℝ)
  have e : ∃ n, target n := ⟨_,h.stop⟩
  refine ⟨Nat.find e,Nat.find_min' e h.stop,?_,Nat.find_spec e⟩
  have dp := h.pos
  cases ht : Nat.find e with
  | zero =>
    rw [pow_zero]
    linarith only [rpow_le_one_of_one_le_of_nonpos h.d1 (show (-0.01:ℝ) ≤ 0 by norm_num)]
  | succ n =>
    have before : d^(-0.01:ℝ) < (1-d^(-0.125:ℝ))^n :=
      lt_of_not_ge (Nat.find_min e (show n < Nat.find e by omega))
    rw [pow_succ,div_eq_mul_inv]
    exact mul_le_mul before.le (by linarith only [h.half]) (by norm_num)
      ((show 0 ≤ d^(-0.01:ℝ) by positivity).trans before.le)

end
end ABSS.Numeric
