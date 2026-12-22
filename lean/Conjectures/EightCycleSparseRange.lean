import Conjectures.EightCycleBoundaryApply
import Conjectures.EightCyclePlaneEndpoint
import Conjectures.EightCyclePathLower

/-! The cubic hypothesis of the path lower bound holds uniformly
on the full sparse range, up to and including the endpoint. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

open Real

variable {c C α : ℝ}

theorem cubic_range {n m : ℕ} (hC : 0 < C) (ht : α ≤ 1/3) (hn : 1 ≤ (n:ℝ))
    (hm : (m:ℝ) ≤ C*n*(n:ℝ)^α) :
    ((m:ℝ)/n)^3 ≤ max 1 (C^3)*n := by
  have pn : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have h : (m:ℝ)/n ≤ C*(n:ℝ)^((1:ℝ)/3) := by
    refine (div_le_iff₀ pn).mpr (hm.trans ?_)
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn ht) hC.le) pn.le
  refine (pow_le_pow_left₀ (by positivity) h 3).trans ?_
  rw [mul_pow,Boundary.cube_root_pow]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) pn.le

theorem sparse_range (ex : Boundary.Examples) (hc : 0 < c) (hC : 0 < C)
    (ha : 0 < α) (ht : α ≤ 1/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      c*n*(n:ℝ)^α ≤ m → (m:ℝ) ≤ C*n*(n:ℝ)^α →
      ∃ h : ℕ, Quad.AtMost n m h ∧ (h:ℝ) ≤ K*(1+((m:ℝ)/n)^4/n) := by
  rcases ht.eq_or_lt with rfl | h
  · exact Boundary.upper ex hc hC
  exact Quad.sparse_upper hc hC ha h

end
end EightCycle
