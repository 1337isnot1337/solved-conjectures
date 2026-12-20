import Conjectures.FourierCircuitBasic

/-! A finite difference bound for summing query costs without integration. -/

namespace FourierDim.Iter
open Real
noncomputable section

/-- Here u is the square root of the initial sparsity and x the
number of classes modulo the current queries. -/
def weight (u x : ℝ) := u * (x/u)^(-0.0005:ℝ)

theorem weight_nonneg {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) : 0 ≤ weight u x := by
  unfold weight
  positivity

theorem weight_le {u x : ℝ} (hu : 0 < u) (hx : u ≤ x) : weight u x ≤ u := by
  exact mul_le_of_le_one_right hu.le (rpow_le_one_of_one_le_of_nonpos
    ((one_le_div hu).mpr hx) (by norm_num))

private theorem tangent {t : ℝ} (ht : 0 < t) :
    1-t ≤ 2000*(t^(-0.0005:ℝ) - 1) := by
  rw [rpow_def_of_pos ht]
  linarith [log_le_sub_one_of_pos ht, add_one_le_exp (log t * (-0.0005))]

theorem telescope {u x y : ℝ} (hu : 0 < u) (hx : 0 < x) (hy : 0 < y) :
    weight u x * (1-y/x) ≤ 2000*(weight u y - weight u x) := by
  have w : weight u y = weight u x * (y/x)^(-0.0005:ℝ) := by
    unfold weight
    rw [mul_assoc, ← mul_rpow (div_nonneg hx.le hu.le) (div_nonneg hy.le hx.le)]
    congr 2
    field_simp
  rw [w]
  linarith only [mul_le_mul_of_nonneg_left (tangent (div_pos hy hx)) (weight_nonneg hu hx.le)]

theorem scale_cost {u x y r : ℝ} (hu : 0 < u) (hx : 0 < x)
    (gain : (x/u)^(1.0005:ℝ)*r ≤ x-y) :
    r ≤ weight u x * (1-y/x) := by
  have p := div_pos hx hu
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos p (1.0005:ℝ))
  refine gain.trans_eq ?_
  unfold weight
  rw [← mul_assoc, mul_left_comm _ u, ← rpow_add p]
  norm_num
  field_simp

end
end FourierDim.Iter
