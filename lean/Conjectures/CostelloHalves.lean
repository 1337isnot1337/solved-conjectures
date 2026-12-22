import Conjectures.CostelloFlatCounts

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

variable {k : ℕ}

theorem half_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    2 * ((x+y)/2)^k ≤ x^k + y^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : 0 ≤ (x-y)*(x^k-y^k) := by
      rcases le_total y x with h|h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
    simp only [pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)]

theorem flat_lower [Nonempty I] (hf : Flat a k) (n : ℕ) :
    2*((n:ℝ)/2)^k ≤ least a n := by
  rw [least,flat_score hf]
  obtain ⟨h0,h1⟩ := redness_bounds (optimum a n)
  simpa using half_bound h0 (sub_nonneg.mpr h1) k

theorem flat_upper [Nonempty I] (hf : Flat a k) (hn : 0 < n) :
    (least a n:ℝ) ≤ 2*((n:ℝ)/2+1)^k := by
  obtain ⟨χ,h,h'⟩ := split_red hn
  obtain ⟨h0,h1⟩ := redness_bounds χ
  refine (Nat.cast_le.mpr (least_le a χ)).trans ?_
  rw [flat_score hf,two_mul]
  exact add_le_add (pow_le_pow_left₀ h0 h k) (pow_le_pow_left₀ (sub_nonneg.mpr h1) h' k)

end
end Costello
