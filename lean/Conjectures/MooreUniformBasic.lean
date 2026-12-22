import Conjectures.MooreRectResult
import Conjectures.MoorePriceResult
import Conjectures.MooreLimitResult

/-! A trace bound for a uniform row error, using the same orthogonal
test as for the repeated-path estimates. -/

namespace MooreGap.Uniform
open Filter Real Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem trace_bound {B F : Matrix V V ℝ} {r : ℝ} (hb : star B * B = 1)
    (err : ∀ i, ∑ j, |F i j - 1| = r) :
    Matrix.trace (B*F) ≤ (Fintype.card V:ℝ)*(1+r) := by
  have bd (i j) : |B j i| ≤ 1 := by
    have eq := Rect.column_sq hb i
    have le := single_le_sum (f:=fun j => B j i ^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    exact abs_le.mpr (by constructor <;> nlinarith)
  have split : Matrix.trace (B*F) = (∑ i, ∑ j, B i j) +
      ∑ i, ∑ j, B i j*(F j i - 1) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [split,mul_add,mul_one]
  refine add_le_add (Rect.ones hb) ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ i, ∑ j, |F i j - 1| := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (bd i j)
    _ = _ := by simp [err]

end
end MooreGap.Uniform
