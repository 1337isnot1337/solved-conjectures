import Conjectures.MubayiPolys

/-! Internal child values near a conditional maximum, and the gain from
turning a continuing node into a stop at fixed root mass. -/
namespace LiuMubayiNonjump.Canopy

variable {t x : ℝ}

private theorem monotone_term {a b : ℝ} (ha : 45/100 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    b*(1-b)^2 ≤ a*(1-a)^2 := by
  have pos : 0 ≤ 2*(a+b)-1-(a^2+a*b+b^2) := by
    have h : 0 ≤ a := by linarith
    have h' : 0 ≤ b := h.trans hab
    linarith only [ha, hab, pow_le_pow_left₀ h (hab.trans hb) 2,
      pow_le_pow_left₀ h' hb 2, mul_le_mul (hab.trans hb) hb h' (by norm_num)]
  linarith only [mul_nonneg (sub_nonneg.mpr hab) pos]

theorem sharp_value (ht : 45/100 < t) (ht' : t ≤ 1/2)
    (hp : x = H t ∨ L t ≤ x ∧ x ≤ V t) : 48/1000 < x ∧ x < 57/1000 := by
  have h₁ := monotone_term ht.le ht' le_rfl
  have h₂ := monotone_term le_rfl ht.le ht'
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by linarith : 1/2 ≤ 1-t) 3
  have h₄ := pow_le_pow_left₀ (by linarith : 0 ≤ 1-t)
    (by linarith : 1-t ≤ 55/100) 3
  rcases hp with rfl | ⟨lo,hi⟩
  · unfold H
    constructor <;> linarith only [h₁,h₂]
  unfold L at lo
  unfold V g at hi
  constructor <;> linarith only [h₁,h₂,h₃,h₄,lo,hi]

theorem stop_gain (ht : 43/100 < t) (ht' : t ≤ 1/2) : 1/500 ≤ H t - V t := by
  have h₁ : 1/4 ≤ (1-t)^2 := by nlinarith
  have h₂ : 1/125 ≤ t/24-(1-t)/60 := by linarith
  have h := mul_le_mul h₁ h₂ (by norm_num) (sq_nonneg (1-t))
  unfold H V g
  linarith only [h]

end LiuMubayiNonjump.Canopy
