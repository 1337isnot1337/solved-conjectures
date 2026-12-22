import Conjectures.ErdosFaudreeOrdmanFourVectors
import Conjectures.ErdosFaudreeOrdmanWeightedCap

/-! The star or square alternative at a violating mass distribution. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift
noncomputable section

open Packing

theorem cell_bound {p g : ℝ} (hp : 0 ≤ p) (low : 4580/10000 ≤ g)
    (hi : 527/1000 < p → 5123/10000 ≤ g) :
    p - g*slope p ≤ 2/7*min 1 (2*p) := by
  have nn : 0 ≤ g := by linarith
  have b := mul_le_mul_of_nonneg_left (show p ≤ slope p from le_max_left _ _) nn
  rcases le_total p (1/2) with h|h
  · rw [min_eq_right (by linarith)]
    linarith [mul_le_mul_of_nonneg_right low hp]
  rw [min_eq_left (by linarith)]
  by_cases d : p ≤ 527/1000
  · linarith [mul_le_mul_of_nonneg_right low hp]
  have a := hi (lt_of_not_ge d)
  rcases le_total p (5858/10000) with k|k
  · linarith [mul_le_mul_of_nonneg_right a hp]
  have c := mul_le_mul_of_nonneg_left
    (show 2*p-5858/10000 ≤ slope p from le_max_right _ _) nn
  linarith [mul_le_mul_of_nonneg_right a (show 0 ≤ 2*p-5858/10000 by linarith)]

theorem alternative {x : Face → ℝ} {Y : Face → Face → ℝ} (h : Dual (masks 4) Y)
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) (bad : 1/7 < bilinear x Y x) :
    Star x Y ∨ Square x Y := by
  by_contra! no
  obtain ⟨v,coords,prices⟩ := vectors h no.1 no.2
  have hc := h.capped_homogeneous hx
  rw [sx] at hc
  have est : bilinear x Y x ≤ 2/7 * bilinear x (cut Y) x := by
    refine (coords.slope_bound h hx).trans ?_
    simp only [bilinear,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases (hx i).eq_or_lt with hi|hi
    · simp [← hi]
    rcases (hx j).eq_or_lt with hj|hj
    · simp [← hj]
    rcases le_or_gt (Y i j) 0 with hn|hn
    · simp [cut,max_eq_left hn,slope_zero]
    obtain ⟨e,f⟩ := prices i j hi hj (h.present i j hn.ne')
    rw [cut,max_eq_right hn.le]
    linarith only [mul_le_mul_of_nonneg_left (cell_bound hn.le e f) (mul_pos hi hj).le]
  linarith

end
end ErdosFaudreeOrdmanRectangle.Four
