import Conjectures.EightCyclePlanePowers

/-! At positive excess above the fourth-root threshold, the
fiber scale is comparable to d⁴/n for d=m/n. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

open Real

theorem precision {c α n m : ℝ} (hc : 0 < c) (ha : 1/4 < α) (hn : 0 < n)
    (hm : c*n*n^α ≤ m) :
    n^gap α ≤ (1/c^4)*(m/n)^4/n := by
  have scale : c*n^α ≤ m/n := (le_div_iff₀ hn).mpr (by linarith only [hm])
  rw [gap,max_eq_right (by linarith : 0 ≤ 4*α-1),rpow_sub hn,rpow_one]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  have eq : n^(4*α) = (n^α)^4 := by
    rw [mul_comm,← rpow_mul_natCast hn.le]
    norm_num
  rw [eq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) scale _

end
end EightCycle.Plane
