import Conjectures.UlamPotential

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

open Real

variable {x y u v c M T : ℝ}

theorem credit_le (x M : ℝ) (px : 0 ≤ x) (pm : 0 < M) (pt : 0 ≤ T) :
    credit x M T ≤ T := by
  have z : 0 ≤ (x/M)^(1/6:ℝ) := by positivity
  exact mul_le_of_le_one_right pt ((div_le_one (by positivity)).mpr (by linarith))

theorem credit_nonneg (px : 0 ≤ x) (pm : 0 < M) (pt : 0 ≤ T) :
    0 ≤ credit x M T := by unfold credit; positivity

theorem credit_mono (py : 0 ≤ y) (h : y ≤ x) (pm : 0 < M) (pt : 0 ≤ T) :
    credit y M T ≤ credit x M T := by
  have px := py.trans h
  have l := rpow_le_rpow (show 0 ≤ y/M by positivity)
    (div_le_div_of_nonneg_right h pm.le) (show (0:ℝ) ≤ 1/6 by norm_num)
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by linarith only [l])) pt

theorem root_sixth (h : 0 ≤ x) : (x^(1/6:ℝ))^6 = x := by
  rw [← rpow_mul_natCast h]
  norm_num

theorem sixth_tangent (pu : 0 < u) (pv : 0 ≤ v) :
    1-(v/u)^6 ≤ 6*(u-v)/u := by
  have t := one_add_mul_le_pow (show -2 ≤ v/u-1 from by
    linarith only [div_nonneg pv pu.le]) 6
  rw [show 1+(v/u-1) = v/u by ring] at t
  rw [show 6*(u-v)/u = 6*(1-v/u) by field_simp]
  push_cast at t
  linarith only [t]

theorem denominator (pu : 0 < u) (h : v ≤ u) :
    (1+u)*(1+v) ≤ 4*max u u⁻¹*u := by
  have a : u^2 ≤ max u u⁻¹*u := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) pu.le
  have b : 1 ≤ max u u⁻¹*u := by
    rw [← inv_mul_cancel₀ pu.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) pu.le
  linarith only [a,b,sq_nonneg (u-1),mul_le_mul_of_nonneg_left (add_le_add_right h 1)
    (show 0 ≤ 1+u by positivity)]

end
end Ulam
