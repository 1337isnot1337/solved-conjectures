import Conjectures.MooreScalarBound

/-! The two principal directions have a separate bound of order z² log z. -/

namespace MooreGap.Scalar
open Filter Real

theorem principal {m : ℕ} (hm : m = 3 ∨ m = 5) :
    ∀ᶠ z : ℝ in atTop, ∀ x w : ℝ, 0 ≤ w → w ≤ 1 → |x| = z+1 →
      log |x| + 3/4 * (R z m x * w) * log z ≤ 50*z^2 * log z := by
  filter_upwards [eventually_ge_atTop (2:ℝ)] with z hz
  intro x w hw hw' hx
  have one : 1 ≤ z := by linarith
  have lp := log_nonneg one
  have t : log |x| ≤ log (z^2) := by
    rw [hx]
    exact log_le_log (by linarith) (by nlinarith)
  rw [log_pow,Nat.cast_ofNat] at t
  have up := weighted hw hw' (by positivity) (at_end hm one hx)
  have le := mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=2)) lp
  linarith only [t,le,lp,mul_le_mul_of_nonneg_right up lp]

end MooreGap.Scalar
