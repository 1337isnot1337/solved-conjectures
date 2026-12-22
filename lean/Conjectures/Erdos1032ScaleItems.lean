import Conjectures.Erdos1032ScaleLamps

/-! The batch sizes form a geometric sum for each fixed family and job. Their total is less than twice the last level times the number of such pairs. -/

namespace Erdos1032.Scale
open Finset
open scoped Classical
noncomputable section

private theorem geometric (k : ℕ) :
    (∑ i : Fin k, (2:ℕ)^i.val) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc,pow_succ]
    simp only [Fin.val_last,Fin.val_castSucc]
    omega

theorem items (k : ℕ) :
    (∑ b : Batch k, Fintype.card (Items b)) ≤ Fintype.card (Family × Job) * (2*2^k) := by
  have sum {A : Type} [Fintype A] :
      (∑ b : A × Fin (k+1), (2:ℕ)^b.2.val) = Fintype.card A * (∑ i : Fin (k+1), 2^i.val) := by
    rw [Fintype.sum_prod_type]
    change (∑ _ : A, ∑ i : Fin (k+1), (2:ℕ)^i.val) = _
    rw [sum_const,card_univ,smul_eq_mul]
  have same (b : Batch k) : Fintype.card (Items b) = 2^b.2.val := word_count _
  rw [sum_congr rfl (fun b _ => same b),sum]
  apply Nat.mul_le_mul_left
  exact (Nat.le_add_right _ 1).trans_eq ((geometric (k+1)).trans (pow_succ' _ _))

end
end Erdos1032.Scale
