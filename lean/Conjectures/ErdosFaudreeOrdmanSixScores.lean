import Conjectures.ErdosFaudreeOrdmanSixWeights
import Conjectures.ErdosFaudreeOrdmanSixDemand

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
open Finset Lift Packing
noncomputable section

variable {i j : Mask}

theorem Bounds.low (h : Bounds i j) : 143/1000 ≤ G i j := by linarith [h.lo]

theorem Bounds.zero (h : Bounds i j) : demand (G i j) (B i j) (1/25) = 0 := by
  unfold demand line K
  rw [max_eq_left (by norm_num : (1414:ℝ)/1000 - 238/100*(1-(1+1/25)/2) ≤ (1+1/25)/2),
    max_eq_left (by linarith [h.lo]),zero_div]

theorem Bounds.linear (h : Bounds i j) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    demand (G i j) (B i j) s ≤ R i j * s := by
  rw [demand, div_le_iff₀ h.denom]
  refine max_le (mul_nonneg (mul_nonneg (r_nn i j) hs) h.denom.le) ?_
  have m := h.mid
  have e := h.endpt
  have u := h.lo
  unfold K at m e ⊢
  unfold line
  rcases le_total s (2/5) with lo|hi
  · rw [max_eq_left (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right m hs,
      mul_le_mul_of_nonneg_right u (sub_nonneg.mpr lo),lo]
  rw [max_eq_right (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right m (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hi)]

theorem Bounds.middle (h : Bounds i j) :
    2*demand (G i j) (B i j) (2/5)^2 ≤ 14/25 := by
  have b : demand (G i j) (B i j) (2/5) ≤ 11/25 :=
    (h.linear (by norm_num) (by norm_num)).trans (by linarith [h.slope_le])
  nlinarith [demand_nn (G i j) (2/5) h.denom]

theorem Bounds.order (h : Bounds i j) :
    demand (G i j) (B i j) (2/5) ≤ demand (G i j) (B i j) 1 := by
  unfold demand line K
  apply div_le_div_of_nonneg_right _ h.denom.le
  rw [max_eq_left (by norm_num : (1414:ℝ)/1000 - 238/100*(1-(1+2/5)/2) ≤ (1+2/5)/2),
      max_eq_right (by norm_num : (1+1:ℝ)/2 ≤ 1414/1000 - 238/100*(1-(1+1)/2))]
  refine max_le (le_max_left _ _) ?_
  by_cases g : G i j ≤ 2/5
  · exact le_trans (by linarith) (le_max_right _ _)
  exact le_trans (by linarith) (le_max_left _ _)

theorem Bounds.one (h : Bounds i j) : demand (G i j) (B i j) 1 ≤ 1 := by
  unfold demand line
  rw [div_le_iff₀ h.denom,one_mul,
      max_eq_right (by norm_num : (1+1:ℝ)/2 ≤ 1414/1000 - 238/100*(1-(1+1)/2))]
  exact max_le h.denom.le (by linarith [h.last])

theorem Bounds.square (h : Bounds i j) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    2*demand (G i j) (B i j) s ^ 2 ≤ s*(1+s) :=
  (demand_bounds h.denom h.low hs ht h.zero h.middle h.order h.one).2.2

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
