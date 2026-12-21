import Conjectures.MooreScalarBasic

/-! Bounds in the variable x²/z, including the principal directions. -/

namespace MooreGap.Scalar

variable {m : ℕ} {z x w : ℝ}

theorem location (hm : m = 3 ∨ m = 5) (hz : 0 < z) (small : |R z m x| ≤ 1/100) :
    x^2 ≤ 4*z := by
  apply (div_le_iff₀ hz).mp
  rcases hm with rfl|rfl
  · rw [three hz] at small
    linarith [(abs_le.mp small).1]
  rw [five hz] at small
  by_contra! bad
  have h := mul_nonneg (sub_nonneg.mpr bad.le) (show 0 ≤ x^2/z by positivity)
  linarith only [h,(abs_le.mp small).2]

theorem near_zero (hm : m = 3 ∨ m = 5) (hz : 0 < z) (hx : x^2 ≤ z) :
    R z m x ≤ ((m/2:ℕ):ℝ) + 1 := by
  have lo : 0 ≤ x^2/z := by positivity
  have hi := (div_le_one hz).mpr hx
  rcases hm with rfl|rfl
  · rw [three hz]
    norm_num
    linarith only [lo]
  rw [five hz]
  norm_num
  linarith only [lo,mul_le_mul_of_nonneg_left hi lo]

theorem at_end (hm : m = 3 ∨ m = 5) (hz : 1 ≤ z) (hx : |x| = z+1) :
    R z m x ≤ 19*z^2 := by
  have p := zero_lt_one.trans_le hz
  have sq : 1 ≤ z^2 := one_le_pow₀ hz
  have lo : 0 ≤ x^2/z := by positivity
  have hi : x^2/z ≤ 4*z := by
    rw [div_le_iff₀ p,← sq_abs,hx]
    nlinarith only [hz,sq]
  rcases hm with rfl|rfl
  · rw [three p]
    linarith only [lo,sq]
  rw [five p]
  linarith only [lo,sq,pow_le_pow_left₀ lo hi 2]

theorem weighted {a b : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hb : 0 ≤ b) (le : a ≤ b) :
    a*w ≤ b :=
  (mul_le_mul_of_nonneg_right le hw).trans (mul_le_of_le_one_right hb hw')

end MooreGap.Scalar
