import Conjectures.MooreSeriesSum
import Conjectures.MooreSeriesBound

/-! A uniform third-order error estimate in the original eigenvalue scale. -/

namespace MooreGap.Series
open Filter Roots

theorem series : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ (i : Fin 5) (x : ℝ),
    |F (t^2) 5 x| ≤ 2*t → |x-t*alpha i| ≤ 2 →
      |x-(t*alpha i - weight i + A (alpha i)/t + B (alpha i)/t^2)| ≤ C/t^3 := by
  have two := cap_two
  refine ⟨4*cap,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop
    (2*(4*(8:ℝ)^5+8^(5-1:ℕ))),controlled] with t one big bound
  intro i x small near
  have pos := zero_lt_one.trans_le one
  have xnear : Near i t (x/t) := by rwa [Near,mul_sub,mul_div_cancel₀ _ pos.ne']
  have xval : |value 5 t (x/t)| ≤ cap/t^3 := by
    refine (scaled_bound (by decide : 1 ≤ 5) pos small).trans ?_
    calc
      _ = 2/t^3 := by norm_num; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right two (by positivity)
  have close := xnear.pair (near_center i pos (bound i).2) one big xval
    (at_center i pos (bound i).1)
  have eq : t * trialCenter i t = t*alpha i - weight i + A (alpha i)/t + B (alpha i)/t^2 := by
    rw [trialCenter,mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ pos.ne',one_mul,offset,displacement]
    ring
  rwa [mul_sub,mul_div_cancel₀ _ pos.ne',eq,← mul_div_assoc] at close

end MooreGap.Series
