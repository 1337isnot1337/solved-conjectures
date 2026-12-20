import Conjectures.UlamGain

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

open Real
variable {x y c M T : ℝ}

/-- A sixth-root potential pays a constant amount at every scale.
One term covers a growing and a decreasing range of extraction costs. -/
theorem credit_drop (px : 0 < x) (py : 0 ≤ y) (h : y ≤ x)
    (pm : 0 < M) (pt : 0 < T) (pc : 0 < c)
    (enough : c * need x M T ≤ x-y) :
    credit y M T + c/24 ≤ credit x M T := by
  let u := (x/M)^(1/6:ℝ)
  let v := (y/M)^(1/6:ℝ)
  have pu : 0 < u := by unfold u; positivity
  have pv : 0 ≤ v := by unfold v; positivity
  have hv : v ≤ u := rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right h pm.le) (by norm_num)
  have eq : (v/u)^6 = y/x := by
    rw [div_pow,show v^6 = y/M from root_sixth (by positivity),
      show u^6 = x/M from root_sixth (by positivity)]
    field_simp
  have bound : c * max u u⁻¹ ≤ T*(1-(v/u)^6) := by
    rw [eq]
    change c * (x/T * max u u⁻¹) ≤ x-y at enough
    field_simp at enough ⊢
    linarith only [enough]
  have g := bound.trans (mul_le_mul_of_nonneg_left (sixth_tangent pu pv) pt.le)
  rw [← mul_div_assoc,le_div_iff₀ pu] at g
  have d := mul_le_mul_of_nonneg_left (denominator pu hv) pc.le
  have b : c/24 ≤ T*(u-v)/((1+u)*(1+v)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [g,d]
  have e : T*(u-v)/((1+u)*(1+v)) = credit x M T - credit y M T := by
    change _ = T*(u/(1+u)) - T*(v/(1+v))
    field_simp
    ring
  exact add_le_of_le_sub_left (b.trans_eq e)

end
end Ulam
