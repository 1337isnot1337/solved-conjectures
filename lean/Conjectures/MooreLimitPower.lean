import Conjectures.MooreLimitScale
import Conjectures.MooreRootsEstimate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A gap smaller than every positive power contributes a vanishing
error on the scale of the logarithm of the cluster separation. -/

namespace MooreGap.Limit
open Filter Real Topology
noncomputable section

variable {d : ℕ → ℕ} {r t : ℕ → ℝ} {C : ℝ}


theorem log_scale {a t : ℝ} (ha : 9 ≤ a) (ht : t = √(a-1)) :
    log a ≤ 3*log t := by
  have big : 2 ≤ t := by
    rw [ht]
    exact le_sqrt_of_sq_le (by linarith)
  have sq : t^2 = a-1 := by rw [ht,sq_sqrt (by linarith)]
  have p : a ≤ t^3 := by
    rw [pow_succ,sq]
    nlinarith
  simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by linarith : 0 < a) p

theorem log_small (pos : 0 < C) (nn : ∀ n, 0 ≤ r n) (grow : Tendsto d atTop atTop)
    (gap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n ≤ (d n:ℝ)^ε) :
    Tendsto (fun n => log (8+C*r n) / log √((d n:ℝ)-1)) atTop (𝓝 0) := by
  have t := Roots.sqrt_growth grow
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [t.eventually_gt_atTop 1] with n hn
    exact ha.trans_le (div_nonneg (log_nonneg (by linarith [mul_nonneg pos.le (nn n)]))
      (log_pos hn).le)
  intro a ha
  have hp : 0 < a/8 := by positivity
  have large := tendsto_log_atTop.comp t
  filter_upwards [grow.eventually_ge_atTop 9,gap _ hp,t.eventually_gt_atTop 1,
    large.eventually_gt_atTop (log (8+C)/(a/8))] with n hn gr gt far
  let x := √((d n:ℝ)-1)
  have lx : 0 < log x := log_pos gt
  have dn : (9:ℝ) ≤ d n := by exact_mod_cast hn
  have dp : 0 < (d n:ℝ) := by linarith
  have up : 8+C*r n ≤ (8+C)*(d n:ℝ)^(a/8) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by norm_num)
      (one_le_rpow (by linarith) hp.le)) (mul_le_mul_of_nonneg_left gr pos.le)
  refine (div_lt_iff₀ lx).mpr ?_
  have h := log_le_log (by have := nn n; positivity) up
  rw [log_mul (by positivity) (by positivity),log_rpow dp] at h
  have f : log (8+C) < log x * (a/8) := (div_lt_iff₀ hp).mp far
  have z : log (d n:ℝ) ≤ 3*log x := log_scale dn rfl
  linarith only [f,h,mul_le_mul_of_nonneg_left z hp.le,mul_pos ha lx]

end
end MooreGap.Limit
