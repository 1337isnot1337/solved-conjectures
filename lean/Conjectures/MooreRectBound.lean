import Conjectures.MooreRectTerms

namespace MooreGap.Rect
open Matrix Finset Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {B : Matrix V V ℝ}

theorem residual (h : star B * B = 1) (Q : Matrix V V ℝ) :
    (∑ i, ∑ j, B i j * Q j i) ≤
      √((Fintype.card V:ℝ) * (∑ x, ∑ y, (Q x y)^2)) := by
  have c := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ : Finset (V × V))
    (fun p => B p.1 p.2) (fun p => Q p.2 p.1)
  simp only [sum_product] at c
  have eq : (∑ i, ∑ j, (Q j i)^2) = ∑ i, ∑ j, (Q i j)^2 := sum_comm
  rw [total_sq h univ,card_univ,eq] at c
  exact Real.le_sqrt_of_sq_le c

theorem ones (h : star B * B = 1) :
    (∑ i, ∑ j, B i j) ≤ (Fintype.card V:ℝ) := by
  have f := full h univ univ
  rw [card_univ,← sq,sqrt_sq (Nat.cast_nonneg _)] at f
  exact (le_abs_self _).trans f

theorem trace_bound (h : star B * B = 1) (F : Matrix V V ℝ)
    (L R : V → Finset V) (forbid : V → V → V) :
    Matrix.trace (B * F) ≤ (Fintype.card V:ℝ) +
      2 * (∑ a, √(((L a).card:ℝ)*(R a).card)) +
      √((Fintype.card V:ℝ) * (∑ x, ∑ y, (F x y - 1 - P L R forbid x y)^2)) := by
  let Q := Matrix.of fun x y => F x y - 1 - P L R forbid x y
  have split : Matrix.trace (B * F) = (∑ i, ∑ j, B i j) +
      (∑ i, ∑ j, B i j * P L R forbid j i) + ∑ i, ∑ j, B i j * Q j i := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show Q j i = F j i - 1 - P L R forbid j i from rfl]
    ring
  rw [split]
  exact add_le_add (add_le_add (ones h) (rectangles h L R forbid)) (residual h Q)

end
end MooreGap.Rect
