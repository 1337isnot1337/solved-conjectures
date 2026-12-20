import Conjectures.ABSSNumDefs

namespace ABSS.Numeric
open Real Filter
noncomputable section

structure Large (d : ℝ) : Prop where
  d1 : 1 ≤ d
  log_lo : 10^12 ≤ log d
  log_hi : 10^12*log d ≤ d^(0.001:ℝ)

theorem large : ∀ᶠ d : ℝ in atTop, Large d := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.001)).const_mul_left
    ((10:ℝ)^12)
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop (10^12),
    h.eventuallyLE] with d hd low high
  have dp := zero_lt_one.trans_le hd
  refine ⟨hd,low,?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ (10:ℝ)^12*log d from mul_nonneg (by positivity) (log_nonneg hd)),
    abs_of_nonneg (show 0 ≤ d^(0.001:ℝ) by positivity)] using high

variable {d B p : ℝ} (h : Large d)
include h

theorem Large.pos : 0 < d := zero_lt_one.trans_le h.d1

theorem Large.power {a b : ℝ} (e : a ≤ b) : d^a ≤ d^b :=
  rpow_le_rpow_of_exponent_le h.d1 e

theorem Large.constant {c a : ℝ} (hc : c ≤ 10^12) (e : 0.001 ≤ a) : c ≤ d^a := by
  refine le_trans ?_ (h.log_hi.trans (h.power e))
  linarith only [hc,h.log_lo]

theorem Large.absorb {c a b : ℝ} (hc : c ≤ 10^12) (e : 0.001+a ≤ b) :
    c*d^a ≤ d^b := by
  refine le_trans (mul_le_mul_of_nonneg_right (h.constant hc le_rfl) (rpow_nonneg h.pos.le _)) ?_
  rw [← rpow_add h.pos]
  exact h.power e

theorem Large.one {a : ℝ} (e : 0 ≤ a) : 1 ≤ d^a := one_le_rpow h.d1 e

theorem Large.half : d^(-0.125:ℝ) ≤ 1/2 := by
  rw [rpow_neg h.pos.le,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h.constant (by norm_num) (by norm_num))

end
end ABSS.Numeric
