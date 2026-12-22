import Conjectures.MooreEvenEstimate
import Conjectures.MooreTestResult
import Conjectures.MooreGapGap

/-! The principal error is negligible compared to the rank.
The trace inequalities then have incompatible constants. -/

namespace MooreGap.Even
open Finset Filter Matrix Spectrum EvenWalk Real Roots
noncomputable section

theorem rank_cost {z a r n : ℝ} (hz : 1 ≤ z) (ha : 0 < a)
    (high : 100 * z^2 * (log z)^(1/8:ℝ) ≤ z^3/100)
    (cap : a ≤ (log z)^(1/8:ℝ)) (size : z^3 ≤ n) (rank : n ≤ r*a) :
    100*z^2 ≤ r/100 := by
  apply le_of_mul_le_mul_right _ ha
  calc
    _ ≤ 100*z^2 * (log z)^(1/8:ℝ) :=
      mul_le_mul_of_nonneg_left cap (by positivity)
    _ ≤ z^3/100 := high
    _ ≤ r*a/100 := by gcongr; exact size.trans rank
    _ = _ := by ring

theorem conflict {y z r : ℝ} (hz : 0 < log z) (cost : 100*z^2 ≤ r/100)
    (upper : 3/4*y*log z ≤ r*(52/100*log z) + 2*(50*z^2*log z))
    (lower : 72/100*r ≤ y) : False := by
  have pos : 0 < r := by
    have ne : z ≠ 0 := by intro e; simp [e] at hz
    linarith only [cost,sq_pos_of_ne_zero ne]
  linarith only [mul_le_mul_of_nonneg_right cost hz.le,upper,
    mul_le_mul_of_nonneg_right lower hz.le,mul_pos pos hz]

theorem small_gap {V : Type} [Fintype V] {d m : ℕ} (hd : 4 ≤ d) (hm : 1 ≤ m)
    (cap : |(Fintype.card V:ℝ)-2*T d m| ≤ logBound d) :
    Joint.gap V d m < T d m := by
  have t := term_le d hm
  rw [pow_one] at t
  have le : ((d-2:ℕ):ℝ) ≤ T d m := by exact_mod_cast le_trans (by omega : d-2 ≤ d-1) t
  exact (half_le_self (abs_nonneg _)).trans_lt ((cap.trans_lt (logBound_le hd)).trans_le le)

end
end MooreGap.Even
