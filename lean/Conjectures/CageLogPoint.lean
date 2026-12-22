import Conjectures.CageLogBound
import Conjectures.CageLogProduct

/-! A logarithmic saving on the distinguished set, with explicit costs
for roots and points outside the spectral interval. -/
namespace MooreGap.Cage.Log
open Roots Finset Real
noncomputable section

def saving (m : ℕ) (z : ℝ) := (49944/100000:ℝ)*((m:ℝ)+1)*log z

theorem gain {z C y : ℝ} {m : ℕ} (hz : 2 ≤ z) (hc : 0 ≤ C)
    (hm : 100000 * (C+1) ≤ (m:ℝ)) (hn : y ≠ 0)
    (h : |y| ≤ z^(-(49948/100000:ℝ)*(m:ℝ))) :
    log |y| + saving m z ≤ -C := by
  have hlog := log_le_log (abs_pos.mpr hn) h
  rw [log_rpow (by linarith : 0 < z)] at hlog
  have low : 0 ≤ 4*(m:ℝ)-49944 := by linarith
  unfold saving
  linarith [mul_le_mul_of_nonneg_right (log_lower hz) low]

theorem point {z C x : ℝ} {a : ℕ → ℝ} {M m j : ℕ} (hz : 2 ≤ z) (hc : 0 ≤ C)
    (hm : 100000 * (C+1) ≤ (m:ℝ)) (hj : 1000*C ≤ (j:ℝ))
    (hb : |p 256 x| + |poly a M x| ≤ C)
    (h : |x| ≤ 2 → p 256 x ≠ 0 → log |p 256 x| ≤ poly a M x)
    (P : Prop) [Decidable P]
    (hp : P → p 256 x ≠ 0 ∧ |p 256 x| ≤ z^(-(49948/100000:ℝ)*(m:ℝ))) :
    log |p 256 x| + (if P then saving m z else 0) ≤
      poly a M x + p j x ^ 2 / 1000 + (if p 256 x = 0 then C else 0) := by
  have low : -C ≤ poly a M x := by
    linarith [neg_le_abs (poly a M x), abs_nonneg (p 256 x)]
  have nn : 0 ≤ p j x ^ 2 / 1000 := by positivity
  by_cases hP : P
  · obtain ⟨hn,hs⟩ := hp hP
    rw [ite_eq_left hP,ite_eq_right hn]
    linarith [gain hz hc hm hn hs]
  rw [ite_eq_right hP,add_zero]
  by_cases hn : p 256 x = 0
  · rw [ite_eq_left hn,hn,abs_zero,log_zero]
    linarith
  rw [ite_eq_right hn,add_zero]
  rcases le_total |x| 2 with hi | ho
  · linarith [h hi hn]
  linarith [log_le_sub_one_of_pos (abs_pos.mpr hn), neg_le_abs (poly a M x), absorb ho hj]

end
end MooreGap.Cage.Log
