import Conjectures.FastJLNested

/-! At level ℓ write z = b^(16ℓ). Then N = k z^64 and r = k z^32. -/
namespace FastJL
open Real
noncomputable section

variable {z N k r s : ℕ}

theorem enough_layers (hz : 1 ≤ z) (hr : r ≤ max 1 s * z^96) :
    ((z:ℝ)⁻¹)^64 * √(r:ℝ) ≤ (z:ℝ)⁻¹ * denom s := by
  have hz₁ : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  have hz₀ : 0 < (z:ℝ) := by linarith
  have h₁ : √(r:ℝ) ≤ denom s * (z:ℝ)^48 := by
    rw [denom,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity),← pow_mul]
    exact_mod_cast hr
  have h₂ : (z:ℝ)^48*z ≤ (z:ℝ)^64 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hz₁ (by decide)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  have hp := denom_pos s
  rw [inv_pow,inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) hz₀,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ hp.le

theorem budget_scale (hk : 0 < k) (hz : 0 < z) (hn : N = k*z^64) :
    budget N k ≤ 72*k*(z:ℝ) := by
  have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  rw [budget,hn,Nat.cast_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (by positivity),log_pow]
  have h : 8+↑(64:ℕ)*log z ≤ 72*(z:ℝ) := by
    push_cast
    linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < z)]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans_eq (by ring)

theorem payment {C : ℝ} (hc : 1 ≤ C) (hk : 0 < k) (hz : 400+16*C ≤ (z:ℝ))
    (hn : N = k*z^64) (hr : r = k*z^32) :
    2*budget N k + 8*C*z ≤ ((z:ℝ)⁻¹)^2 * r / 2 := by
  have hz₁ : 1 ≤ (z:ℝ) := by linarith
  have hz₀ : 0 < (z:ℝ) := by linarith
  have hz₀' : 0 < z := by exact_mod_cast hz₀
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hc₀ : 0 < C := by linarith
  have h₁ : 288+16*C ≤ (z:ℝ)^29 :=
    (show 288+16*C ≤ (z:ℝ)^1 by rw [pow_one]; linarith).trans
      (pow_le_pow_right₀ hz₁ (by decide))
  calc
    _ ≤ 2*(72*k*(z:ℝ)) + 8*C*z*k :=
      add_le_add (mul_le_mul_of_nonneg_left (budget_scale hk hz₀' hn) (by norm_num))
        (le_mul_of_one_le_right (by positivity) hk₁)
    _ = (288+16*C) * ((k:ℝ)*z/2) := by ring
    _ ≤ (z:ℝ)^29 * ((k:ℝ)*z/2) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [hr,Nat.cast_mul,Nat.cast_pow]; field_simp

end
end FastJL
