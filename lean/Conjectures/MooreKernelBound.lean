import Conjectures.MooreKernelBasic

/-! Absolute row sums for the detector polynomial. -/

namespace MooreGap.Kernel
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A B C : Matrix V V ℝ} {M : ℝ}

omit [DecidableEq V] in
theorem row_mul {a b : ℝ} (ha : ∀ i, ∑ j, |A i j| ≤ a)
    (hb : ∀ i, ∑ j, |B i j| ≤ b) (i : V) : ∑ j, |(A*B) i j| ≤ a*b := by
  have bp : 0 ≤ b := (sum_nonneg fun _ _ => abs_nonneg _).trans (hb i)
  calc
    _ ≤ ∑ j, ∑ k, |A i k| * |B k j| := by
      refine sum_le_sum fun j _ => ?_
      simp only [Matrix.mul_apply,← abs_mul]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ k, |A i k| * ∑ j, |B k j| := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ k, |A i k| * b := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (ha i) bp

theorem row_identity (i : V) : ∑ j, |(1 : Matrix V V ℝ) i j| = 1 := by
  simp [Matrix.one_apply,apply_ite abs]

theorem row_sub {a : ℝ} (ha : ∀ i, ∑ j, |A i j| ≤ a) (i : V) :
    ∑ j, |(1-A) i j| ≤ 1+a := by
  calc
    _ ≤ ∑ j, (|(1 : Matrix V V ℝ) i j| + |A i j|) :=
      sum_le_sum fun _ _ => abs_sub _ _
    _ ≤ _ := by rw [sum_add_distrib,row_identity]; exact add_le_add_right (ha i) _

theorem row_pow (ha : ∀ i, ∑ j, |A i j| ≤ 2) (L : ℕ) (i : V) :
    ∑ j, |(A^L) i j| ≤ 2^L := by
  induction L generalizing i with
  | zero => rw [pow_zero,pow_zero,row_identity]
  | succ L ih => rw [pow_succ,pow_succ]; exact row_mul ih ha i

theorem row_bound (rows : ∀ i, ∑ j, |C i j| ≤ M) (hm : 1 ≤ M) (L : ℕ) (i : V) :
    ∑ j, |H C M L i j| ≤ 1 + 2^L := by
  have pos : 0 < M := by linarith
  have aux (j : V) : ∑ k, |((M^2)⁻¹ • (C*C)) j k| ≤ 1 := by
    simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (show 0 < (M^2)⁻¹ by positivity),← mul_sum]
    rw [← div_eq_inv_mul,div_le_one (pow_pos pos _),sq]
    exact row_mul rows rows j
  have aux' (j : V) : ∑ k, |(1 - (M^2)⁻¹ • (C*C)) j k| ≤ 2 := by
    simpa only [one_add_one_eq_two] using row_sub aux j
  exact row_sub (row_pow aux' L) i

end
end MooreGap.Kernel
