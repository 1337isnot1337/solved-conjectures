import Conjectures.FastJLAmplify

/-! Six amplifications suffice on a grid of ratio b^1024.
The extra factor of two in the last estimate pays for the sparse nets. -/
namespace FastJL
open Real
noncomputable section

def rate (b a : ℕ) : ℝ := ((b:ℝ)^a)⁻¹
variable {b a i : ℕ}

theorem rate_pos (hb : 1 < b) (a : ℕ) : 0 < rate b a := by
  have : 0 < b := by omega
  unfold rate
  positivity

theorem grid_big (hb : 1 < b) : 1 < b^1024 :=
  one_lt_pow₀ hb (by norm_num)

theorem power_gap (hb : 1 < b) (h : i+1 ≤ a) : 2*(b:ℝ)^i ≤ (b:ℝ)^a := by
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hb₁ : 1 ≤ (b:ℝ) := by linarith
  refine le_trans ?_ (pow_le_pow_right₀ hb₁ h)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hb' (by positivity)

theorem ratio_high (hb : 1 < b) (ha : a*4+1 ≤ 1024) :
    2 ≤ ratio (b^1024) (rate b a) := by
  have hb₀ : 0 < b := by omega
  rw [ratio,rate,Nat.cast_pow,inv_pow,← pow_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact power_gap hb ha

theorem rate_next (hb : 1 < b) (hi : i+1 ≤ a*2) : 2 * (rate b a)^2 ≤ rate b i := by
  have hb₀ : 0 < b := by omega
  rw [rate,rate,inv_pow,← pow_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact power_gap hb hi

theorem ratio_low (hb : 1 < b) (ha : 1024+5 ≤ a*4) :
    ratio (b^1024) (2 * rate b a) ≤ 1/2 := by
  have hb₀ : 0 < b := by omega
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hh : (b:ℝ)^1024 * 2^5 ≤ (b:ℝ)^(a*4) := by
    refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ (b:ℝ) by linarith) ha)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hb' _) (by positivity)
  rw [ratio,rate,Nat.cast_pow,mul_pow,inv_pow,← pow_mul,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  linarith

theorem powers_step (hb : 1 < b) (h : Powers (b^1024) (rate b a))
    (ha : a*4+1 ≤ 1024) (hi : i+1 ≤ a*2) : Powers (b^1024) (rate b i) :=
  h.next (grid_big hb) (rate_pos hb _) (ratio_high hb ha) (rate_next hb hi)

theorem powers_strong (hb : 1 < b) (h : Powers (b^1024) (rate b 8)) :
    ∃ q : ℝ, 0 < q ∧ ratio (b^1024) (2*q) ≤ 1/2 ∧ Powers (b^1024) q := by
  have h₁ := powers_step (i:=15) hb h (by decide) (by decide)
  have h₂ := powers_step (i:=29) hb h₁ (by decide) (by decide)
  have h₃ := powers_step (i:=57) hb h₂ (by decide) (by decide)
  have h₄ := powers_step (i:=113) hb h₃ (by decide) (by decide)
  have h₅ := powers_step (i:=225) hb h₄ (by decide) (by decide)
  have h₆ := powers_step (i:=449) hb h₅ (by decide) (by decide)
  exact ⟨_,rate_pos hb _,ratio_low hb (by decide),h₆⟩

end
end FastJL
