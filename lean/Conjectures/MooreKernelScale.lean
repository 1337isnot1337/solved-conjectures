import Conjectures.MooreKernelResult

namespace MooreGap.Kernel
open Real Filter Asymptotics
noncomputable section

theorem length_exists {z M : ℝ} (hz : 256 ≤ log z) (hm : 1 ≤ M)
    (cap : M ≤ (log z)^(1/8:ℝ)/4) :
    ∃ L : ℕ, (2*M)^8 ≤ (L:ℝ) ∧ (L:ℝ) ≤ log z / 128 := by
  have hl : 0 ≤ log z := by linarith
  have hpow : ((log z)^(1/8:ℝ))^8 = log z := by
    rw [← Real.rpow_mul_natCast hl]
    norm_num
  have h : (2*M)^8 ≤ log z/256 := by
    calc
      _ ≤ ((log z)^(1/8:ℝ)/2)^8 :=
        pow_le_pow_left₀ (by linarith) (by linarith only [cap]) _
      _ = _ := by rw [div_pow,hpow]; norm_num
  refine ⟨⌈(2*M)^8⌉₊,Nat.le_ceil _,?_⟩
  have up := Nat.ceil_lt_add_one (show 0 ≤ (2*M)^8 by positivity)
  linarith only [hz,h,up]

theorem length_power {z : ℝ} {L : ℕ} (hz : 0 < z) (hl : (L:ℝ) ≤ log z/128) :
    1 + (2:ℝ)^L ≤ 2*z^(1/2:ℝ) := by
  have h : (2:ℝ)^L ≤ z^(1/2:ℝ) := calc
    _ ≤ (exp 1)^L := pow_le_pow_left₀ (by norm_num)
      (by linarith only [add_one_le_exp 1]) _
    _ ≤ _ := by
      rw [← exp_nat_mul,rpow_def_of_pos hz,exp_le_exp]
      linarith only [hl,Nat.cast_nonneg (α := ℝ) L]
  linarith only [h,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := L)]

theorem error_small {ε K : ℝ} (he : 0 < ε) (hk : 0 ≤ K) :
    ∀ᶠ z : ℝ in atTop, ∀ L : ℕ, (L:ℝ) ≤ log z/128 →
      (1 + log z ^ (1/8:ℝ)) * (K/z) * (1+2^L) ≤ ε := by
  have ph : (0:ℝ) < 1/2 := by norm_num
  have h := ((isLittleO_log_rpow_rpow_atTop 0 ph).add
    (isLittleO_log_rpow_rpow_atTop (1/8) ph)).const_mul_left (2*K)
  filter_upwards [eventually_ge_atTop 1,h.def he] with z hz hlim
  intro L hl
  have p : 0 < z := by linarith
  have lp : 0 ≤ log z := log_nonneg hz
  have half : 0 ≤ z^(1/2:ℝ) := by positivity
  simp only [rpow_zero,Real.norm_eq_abs,abs_of_nonneg half] at hlim
  have scale := (le_abs_self _).trans hlim
  calc
    _ ≤ (1 + log z ^ (1/8:ℝ)) * (K/z) * (2*z^(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (length_power p hl) (by positivity)
    _ = (2*K*(1 + log z ^ (1/8:ℝ))) * z^(1/2:ℝ)/z := by ring
    _ ≤ ε*z^(1/2:ℝ) * z^(1/2:ℝ)/z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right scale half) p.le
    _ = ε := by
      rw [mul_assoc,← Real.rpow_add p,show (1/2:ℝ)+1/2 = 1 by norm_num,rpow_one,
        mul_div_cancel_right₀ _ p.ne']

end
end MooreGap.Kernel
