import Conjectures.MooreRectBasic

/-! Squared norms of columns and their sums. -/

namespace MooreGap.Rect
open Matrix Finset Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {B : Matrix V V ℝ}

theorem columns (h : star B * B = 1) (j k : V) :
    ∑ i, B i j * B i k = if j = k then 1 else 0 := by
  have e := congrFun (congrFun h j) k
  simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,conjTranspose_apply,
    star_trivial,Matrix.one_apply] using e

theorem column_sq (h : star B * B = 1) (j : V) :
    ∑ i, (B i j)^2 = 1 := by simp [sq,columns h]

theorem total_sq (h : star B * B = 1) (L : Finset V) :
    ∑ i, ∑ j ∈ L, (B i j)^2 = (L.card:ℝ) := by
  rw [sum_comm]
  simp [column_sq h]

theorem rows_sq (h : star B * B = 1) (L : Finset V) :
    ∑ i, (∑ j ∈ L, B i j)^2 = (L.card:ℝ) := by
  calc
    _ = ∑ i, ∑ j ∈ L, ∑ k ∈ L, B i j * B i k := by
      simp only [sq,sum_mul]
      simp only [mul_sum]
    _ = ∑ j ∈ L, ∑ k ∈ L, ∑ i, B i j * B i k := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      have diag (j : V) (hj : j ∈ L) : ∑ k ∈ L, ∑ i, B i j * B i k = 1 := by
        simp [columns h,hj]
      rw [sum_congr rfl diag,sum_const,nsmul_eq_mul,mul_one]

omit [DecidableEq V] in
theorem from_square (L R : Finset V) (v : V → ℝ)
    (e : ∑ i, (v i)^2 ≤ (L.card:ℝ)) :
    |∑ i ∈ R, v i| ≤ √((L.card:ℝ)*R.card) := by
  have small : ∑ i ∈ R, (v i)^2 ≤ (L.card:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => sq_nonneg _)).trans e
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have step : (∑ i ∈ R, v i)^2 ≤ (∑ i ∈ R, (v i)^2)*(R.card:ℝ) := by
    simpa using sum_mul_sq_le_sq_mul_sq R v (fun _ => 1)
  exact step.trans (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))

theorem full (h : star B * B = 1) (L R : Finset V) :
    |∑ i ∈ R, ∑ j ∈ L, B i j| ≤ √((L.card:ℝ)*R.card) :=
  from_square L R (fun i => ∑ j ∈ L, B i j) (rows_sq h L).le

theorem deleted (h : star B * B = 1) (L R : Finset V) (f : V → V) :
    |∑ i ∈ R, (if f i ∈ L then B i (f i) else 0)| ≤ √((L.card:ℝ)*R.card) := by
  apply from_square
  refine (sum_le_sum ?_).trans (total_sq h L).le
  intro i _
  split
  next hi => exact single_le_sum (f := fun j => B i j ^ 2) (fun _ _ => sq_nonneg _) hi
  next => simp only [zero_pow (by decide : 2 ≠ 0)]; exact sum_nonneg fun _ _ => sq_nonneg _

end
end MooreGap.Rect
