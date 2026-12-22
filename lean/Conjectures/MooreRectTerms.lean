import Conjectures.MooreRectSquare

namespace MooreGap.Rect
open Matrix Finset Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {B : Matrix V V ℝ}

theorem slice (B : Matrix V V ℝ) (L R : Finset V) (f : V → V) :
    (∑ i, ∑ j, B i j * if j ∈ L ∧ i ∈ R ∧ j ≠ f i then (1:ℝ) else 0) =
      (∑ i ∈ R, ∑ j ∈ L, B i j) - ∑ i ∈ R, (if f i ∈ L then B i (f i) else 0) := by
  rw [← sum_sub_distrib,← Fintype.sum_ite_mem R]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · rw [ite_eq_left hi]
    calc
      _ = ∑ j ∈ L, (B i j - if j = f i then B i j else 0) := by
        rw [← Fintype.sum_ite_mem L]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ L <;> by_cases he : j = f i <;> simp [hi,hj,he]
      _ = _ := by rw [sum_sub_distrib,sum_ite_eq']
  · simp [hi]

theorem one (h : star B * B = 1) (L R : Finset V) (f : V → V) :
    (∑ i, ∑ j, B i j * if j ∈ L ∧ i ∈ R ∧ j ≠ f i then (1:ℝ) else 0) ≤
      2 * √((L.card:ℝ)*R.card) := by
  rw [slice,two_mul]
  exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (full h L R)
    (deleted h L R f)))

theorem rectangles (h : star B * B = 1) (L R : V → Finset V) (forbid : V → V → V) :
    (∑ i, ∑ j, B i j * P L R forbid j i) ≤
      2 * ∑ a, √(((L a).card:ℝ)*(R a).card) := by
  simp only [P_apply,mul_sum]
  have eq (i : V) : (∑ j, ∑ a, B i j *
      if j ∈ L a ∧ i ∈ R a ∧ j ≠ forbid a i then (1:ℝ) else 0) =
      ∑ a, ∑ j, B i j *
        if j ∈ L a ∧ i ∈ R a ∧ j ≠ forbid a i then (1:ℝ) else 0 := sum_comm
  simp only [eq]
  rw [sum_comm]
  exact sum_le_sum fun a _ => one h (L a) (R a) (forbid a)

end
end MooreGap.Rect
