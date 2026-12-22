import Conjectures.FourierListScale

namespace FourierDim.Hidden
open Real
noncomputable section

variable {s C q p x : ℝ}

theorem log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log a ≤ log b + a / b - 1 := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  linarith only [h]

theorem adjusted_nonneg (hx : 0 < x) (hp : 0 < p) :
    0 ≤ x * log (x/p) - x + p := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hx)) hx.le
  rw [log_div hp.ne' hx.ne',mul_sub x (p/x),mul_div_cancel₀ _ hx.ne',mul_one] at h
  rw [log_div hx.ne' hp.ne']
  linarith only [h]

theorem Scale.tiny (h : Scale s C) (h0 : 1 ≤ q) (hq : s^(0.495:ℝ) ≤ q)
    (hp : 0 < p) (hc : p ≤ C*s^(-0.506:ℝ)) (hx : 0 < x)
    (ht : x/p ≤ s^(0.0005:ℝ)) : log (1+s*x/q) ≤ s^(-0.00025:ℝ) := by
  have hs := h.pos
  have arg : 0 < 1+s*x/q := by positivity
  refine (show log (1+s*x/q) ≤ s*x/q by linarith only [log_le_sub_one_of_pos arg]).trans ?_
  have m := mul_le_mul (h.reduce hq hc) ht (by positivity) (by positivity)
  rw [show s*p/q*(x/p) = s*x/q by field_simp, ← rpow_add hs] at m
  convert m using 1
  norm_num

theorem Scale.middle (h : Scale s C) (h0 : 1 ≤ q) (hq : s^(0.495:ℝ) ≤ q)
    (hp : 0 < p) (hc : p ≤ C*s^(-0.506:ℝ)) (hx : 0 < x)
    (ht : s^(0.0005:ℝ) ≤ x/p) (hi : x/p ≤ s^2) :
    log (1+s*x/q) ≤ (1-0.0000625)*(log (x/p)-1) := by
  have hs := h.pos
  have z : 1 ≤ s^(-0.0005:ℝ) * (x/p) := by
    rw [rpow_neg hs.le,le_inv_mul_iff₀ (by positivity)]
    simpa using ht
  have m := mul_le_mul_of_nonneg_right ((h.reduce hq hc).trans
    (rpow_le_rpow_of_exponent_le h.one (by norm_num : (-0.00075:ℝ) ≤ -0.0005)))
    (div_pos hx hp).le
  rw [show s*p/q*(x/p) = s*x/q by field_simp] at m
  have upper : 1+s*x/q ≤ s^(-0.00025:ℝ)*(x/p) := by
    linarith only [z,m,mul_le_mul_of_nonneg_right h.twice (div_pos hx hp).le]
  have l := log_le_log (by positivity) upper
  rw [log_mul (by positivity) (by positivity),log_rpow hs] at l
  have u := log_le_log (div_pos hx hp) hi
  rw [log_pow] at u
  push_cast at u
  linarith only [u,l,h.log_lo]

theorem Scale.large (h : Scale s C) (h0 : 1 ≤ q) (_hp : 0 < p) (hx : 0 < x) (hl : x ≤ 1)
    (ht : s^2 ≤ x/p) : log (1+s*x/q) ≤ (1-0.0000625)*(log (x/p)-1) := by
  have hs := h.pos
  have z : s*x/q ≤ s := (div_le_iff₀ (by positivity)).2
    (mul_le_mul_of_nonneg_left (hl.trans h0) hs.le)
  have l := log_le_log (by positivity : 0 < 1+s*x/q)
    (show 1+s*x/q ≤ 2*s by linarith only [z,h.one])
  rw [log_mul (by norm_num) hs.ne'] at l
  have u := log_le_log (by positivity) ht
  rw [log_pow] at u
  push_cast at u
  linarith only [u,l,h.log_lo,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end
end FourierDim.Hidden
