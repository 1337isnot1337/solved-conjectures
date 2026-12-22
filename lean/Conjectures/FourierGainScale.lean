import Conjectures.FourierListBound

/-! The two logarithms in the rank estimate cost less than the gap of
0.0005 between the exponents for the stationary mass and the collision count. -/

namespace FourierDim.Info
open Filter Real Topology
noncomputable section

theorem tape_small :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ 2*(n:ℝ)^(0.495:ℝ) →
    2*(n:ℝ)^(0.50025:ℝ) * (2 * (((q * steps n:ℕ):ℝ) * log n) / log 2) *
      (20000*(n:ℝ)^(-0.99575:ℝ)) < 1/2 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.00025))
  have e : Tendsto (fun n : ℕ => log n / (n:ℝ)^(0.00025:ℝ)) atTop (𝓝 0) :=
    h.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have small := ((steps_error.mul e).const_mul (160000 / log 2))
  rw [mul_zero,mul_zero] at small
  filter_upwards [(tendsto_order.mp small).2 (1/2) (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n b hn q hq
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le one
  have hl := log_nonneg one
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [Nat.cast_mul]
  refine lt_of_le_of_lt ?_ b
  calc
    _ ≤ 2*(n:ℝ)^(0.50025:ℝ) * (2 * (2 * (n:ℝ)^(0.495:ℝ) * steps n * log n) / log 2) *
        (20000*(n:ℝ)^(-0.99575:ℝ)) := by gcongr
    _ = _ := by
      have pe : (n:ℝ)^(0.50025:ℝ) * (n:ℝ)^(0.495:ℝ) * (n:ℝ)^(-0.99575:ℝ) =
          (n:ℝ)^(-0.00025:ℝ) * (n:ℝ)^(-0.00025:ℝ) := by
        rw [← rpow_add hn',← rpow_add hn',← rpow_add hn']
        norm_num
      simp only [div_eq_mul_inv, ← rpow_neg hn'.le]
      linear_combination (160000 * (steps n:ℝ) * log n * (log 2)⁻¹) * pe

end
end FourierDim.Info
