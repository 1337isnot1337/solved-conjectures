import Conjectures.ABSSNumPower

namespace ABSS.Numeric
open Real Filter
noncomputable section

variable {d B p : ℝ} (h : Large d)
include h

theorem Large.rare {w : ℝ} (high : d^(0.1:ℝ)/64 ≤ w) :
    exp (-w) ≤ d^(-101:ℝ) := by
  rw [rpow_def_of_pos h.pos (-101),exp_le_exp]
  have bound := h.log_hi.trans (h.power (b:=0.1) (by norm_num))
  linarith only [bound,h.log_lo,high]

theorem Large.trial : 2*exp (-(d^(0.29:ℝ)*d^(-0.19:ℝ))/2) ≤ d^(-100:ℝ) := by
  rw [neg_div,← rpow_add h.pos]
  have ev : d^(0.1:ℝ)/64 ≤ d^((0.29:ℝ) + -0.19)/2 := by
    rw [show (0.29:ℝ) + -0.19 = 0.1 by norm_num]
    linarith only [h.one (a:=0.1) (by norm_num)]
  exact (mul_le_mul_of_nonneg_left (h.rare ev) (by norm_num : (0:ℝ) ≤ 2)).trans
    (h.absorb (by norm_num) (by norm_num))

theorem Large.reject {u : ℝ} (low : d^(0.8:ℝ) ≤ u) :
    8*(exp (-(d^(-0.125:ℝ)*u)/4) + exp (-(d^(-0.19:ℝ)*u)/64)) ≤ d^(-100:ℝ) := by
  have dp := h.pos
  have help {a : ℝ} (e : 0.1 ≤ a+0.8) : d^(0.1:ℝ) ≤ d^a*u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
    rw [← rpow_add dp]
    exact h.power e
  have b1 : d^(0.1:ℝ)/64 ≤ d^(-0.125:ℝ)*u/4 := by
    linarith only [help (a:=-0.125) (by norm_num),h.one (a:=0.1) (by norm_num)]
  have b2 : d^(0.1:ℝ)/64 ≤ d^(-0.19:ℝ)*u/64 :=
    div_le_div_of_nonneg_right (help (by norm_num)) (by norm_num)
  rw [neg_div,neg_div]
  have cap : 16*d^(-101:ℝ) ≤ d^(-100:ℝ) := h.absorb (by norm_num) (by norm_num)
  linarith only [h.rare b1,h.rare b2,cap]

end
end ABSS.Numeric
