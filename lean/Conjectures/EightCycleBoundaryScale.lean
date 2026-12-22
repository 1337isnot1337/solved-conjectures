import Conjectures.EightCycleBoundaryOrder
import Conjectures.EightCyclePlanePrecision

/-! Translate the finite example's density and obstruction size
to the prescribed number of edges and the scale d⁴/n. -/

namespace EightCycle.Boundary
open Finset Filter
open scoped Classical
noncomputable section

variable {n m t D L : ℕ} {c C : ℝ}

theorem enough_edges (hC : 0 < C) (hD : 8*C*(4*2^64) ≤ D)
    (hi : (n:ℝ)^((1:ℝ)/3) ≤ 4*2^64*(t:ℝ)^64)
    (hm : (m:ℝ) ≤ C*n*(n:ℝ)^((1:ℝ)/3)) : 2*4*m ≤ n*(D*t^64) := by
  have h : (2:ℝ)*4*m ≤ n*(D*(t:ℝ)^64) := by
    calc
      _ ≤ 2*4*(C*n*(4*2^64*(t:ℝ)^64)) := by
        apply mul_le_mul_of_nonneg_left (hm.trans _) (by positivity)
        exact mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (n:ℝ)*(8*C*(4*2^64)*(t:ℝ)^64) := by ring
      _ ≤ _ := by gcongr
  exact_mod_cast h

theorem boundary_cap (L : ℕ) (hc : 0 < c) (hn : 0 < (n:ℝ))
    (fit : (t:ℝ)^64 ≤ (n:ℝ)^((1:ℝ)/3))
    (hm : c*n*(n:ℝ)^((1:ℝ)/3) ≤ m) :
    ((L*t^64:ℕ):ℝ) ≤ ((L:ℝ)+1)*(1/c^4)*(1+((m:ℝ)/n)^4/n) := by
  have hi := Plane.precision hc (by norm_num : (1:ℝ)/4 < 1/3) hn hm
  rw [show Plane.gap (1/3) = 1/3 by unfold Plane.gap; norm_num, mul_div_assoc] at hi
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc]
  refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (by positivity) (by positivity)
  exact (fit.trans hi).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity))

end
end EightCycle.Boundary
