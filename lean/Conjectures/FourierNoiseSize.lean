import Conjectures.FourierNoiseLists

namespace FourierDim.Info
open Filter Real Topology
noncomputable section

theorem small_tape_error :
    ∀ᶠ n : ℕ in atTop, ∀ t < steps n, (t:ℝ) * √((n:ℝ)^(-0.00025:ℝ)) ≤ 1/12 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.000125)).const_mul_left
    (8000001:ℝ)
  have b : Tendsto (fun n : ℕ => 8000001 * log n / (n:ℝ)^(0.000125:ℝ)) atTop (𝓝 0) :=
    h.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_steps,(tendsto_order.mp b).2 (1/12) (by norm_num)]
    with n hstep hn t ht
  rw [sqrt_eq_rpow,← rpow_mul (Nat.cast_nonneg n),
    show (-0.00025:ℝ)*(1/2) = -0.000125 by norm_num,
    rpow_neg (Nat.cast_nonneg n),← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right ((Nat.cast_le.mpr ht.le).trans hstep)
    (by positivity)).trans hn.le

end
end FourierDim.Info
