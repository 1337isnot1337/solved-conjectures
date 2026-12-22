import Conjectures.MubayiPolys

/-! Complete the square after replacing the child mass in the
denominator by the full mass away from the root. The denominator
is then positive also when both local coefficients vanish. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {t a b u v x y : ℝ}

def correction (t : ℝ) := 9*t/(100*(1+9*t))

theorem correction_nonneg (ht : 0 ≤ t) : 0 ≤ correction t := by
  unfold correction
  positivity

theorem correction_mul (ht : 0 ≤ t) : correction t * (1+9*t) = 9*t/100 := by
  have h : 0 < 1+9*t := by positivity
  unfold correction
  field_simp

theorem child_penalty (ht : 0 ≤ t) (ha : 0 ≤ a) (size : a ≤ 1-t) (hx : x ≤ A u) :
    t*u*(1-u)+a*x ≤ t/4+a*(g-correction t) := by
  let z := max (u-1/5) 0
  have nearer : (z-3/10)^2 ≤ (u-1/2)^2 := by
    unfold z
    rcases le_total u (1/5) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith [sq_nonneg (u-1/5)]
    rw [max_eq_left (sub_nonneg.mpr h)]
    exact le_of_eq (by ring)
  have base : a * correction t ≤ t*(z-3/10)^2 + (a/10)*z^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+9*t)
    rw [mul_assoc a, correction_mul ht]
    have pos := mul_nonneg (show 0 ≤ 1-t-a by linarith)
      (show 0 ≤ 10*t*(z-3/10)^2+a*z^2 by positivity)
    linarith only [pos,sq_nonneg ((10*t+a)*z - 3*t)]
  change x ≤ g - 1/10*z^2 at hx
  linarith only [base,mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left nearer ht]

end
end LiuMubayiNonjump.Canopy
