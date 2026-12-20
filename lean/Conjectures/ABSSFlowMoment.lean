import Conjectures.CliqueFreePackingFlow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! A second moment estimate for the total weight in a subrectangle. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

open CliqueFreePacking

variable {V : Type} {X I A J : Finset V} {w : V → V → ℝ}

private theorem squares (excess : ∀ i ∈ I, ∑ j ∈ I, max ((∑ x ∈ X, w x i * w x j)-(X.card:ℝ)) 0 ≤
      (X.card:ℝ)^2/100)
    (sub : J ⊆ I) :
    ∑ x ∈ X, (∑ i ∈ J, w x i)^2 ≤
      (J.card:ℝ) * (J.card * (X.card:ℝ) + (X.card:ℝ)^2/100) := by
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (g:=fun _ => J.card * (X.card:ℝ) + (X.card:ℝ)*(X.card:ℝ)/100)
    (s:=J) ?_).trans_eq
  · rw [sum_const,nsmul_eq_mul]
  intro i hi
  rw [sum_comm]
  have small := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _)).trans
    (excess i (sub hi))
  calc
    _ ≤ ∑ j ∈ J, ((X.card:ℝ) + max ((∑ x ∈ X, w x i * w x j)-(X.card:ℝ)) 0) := by
      apply sum_le_sum
      intro j _
      simp_rw [mul_comm (w _ j) (w _ i)]
      exact (sub_le_iff_le_add'.mp (le_max_left _ _))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      rw [pow_two] at small
      exact add_le_add_right small _

theorem moment (excess : ∀ i ∈ I, ∑ j ∈ I, max ((∑ x ∈ X, w x i * w x j)-(X.card:ℝ)) 0 ≤
      (X.card:ℝ)^2/100)
    (rows : A ⊆ X) (cols : J ⊆ I) :
    (mass w A J)^2 ≤ (A.card:ℝ) *
      ((J.card:ℝ) * (J.card * (X.card:ℝ) + (X.card:ℝ)^2/100)) := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun x => ∑ i ∈ J, w x i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg rows (fun _ _ _ => sq_nonneg _)).trans
      (squares excess cols)) (Nat.cast_nonneg _))

end
end ABSS.Flow
