import Conjectures.SaxtonDerivative

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {i k : I}

theorem pure_coefficient (hi : i ∈ R) (c : I → J → K) (B : Finset J) :
    (product c R B).coeff (Finsupp.single i B.card) = ∏ j ∈ B, c i j := by
  induction B using Finset.induction_on with
  | empty => simp [product]
  | @insert j B hj ih =>
    have hh : product c R (insert j B) = col c R j * product c R B := prod_insert hj
    rw [hh,col,sum_mul,coeff_sum,sum_eq_single_of_mem i hi]
    · rw [mul_assoc,coeff_C_mul,card_insert_of_notMem hj,Nat.add_comm,Finsupp.single_add,
        coeff_X_mul,ih,prod_insert hj]
    · intro l _ hl
      rw [mul_assoc,coeff_C_mul,coeff_X_mul',ite_eq_right (by
        simp [hl]),mul_zero]

def pairExp (i k : I) (u v : ℕ) := Finsupp.single i u + Finsupp.single k v

omit [DecidableEq J] in
theorem pair_col (hik : i ≠ k) (c : I → J → K) (j : J) :
    col c {i,k} j = C (c i j)*X i + C (c k j)*X k := by simp [col,hik]

theorem pair_step (hik : i ≠ k) (c : I → J → K) {j : J} (hj : j ∉ B) (u v : ℕ) :
    (product c {i,k} (insert j B)).coeff (pairExp i k (u+1) (v+1)) =
      c i j * (product c {i,k} B).coeff (pairExp i k u (v+1)) +
      c k j * (product c {i,k} B).coeff (pairExp i k (u+1) v) := by
  have he : product c {i,k} (insert j B) = col c {i,k} j * product c {i,k} B := prod_insert hj
  have h₁ : pairExp i k (u+1) (v+1) = Finsupp.single i 1 + pairExp i k u (v+1) := by
    rw [pairExp,pairExp,Finsupp.single_add];ac_rfl
  have h₂ : pairExp i k (u+1) (v+1) = Finsupp.single k 1 + pairExp i k (u+1) v := by
    rw [pairExp,pairExp,Finsupp.single_add k,← add_assoc,add_comm _ (Finsupp.single k 1)]
  rw [he,pair_col hik,add_mul,mul_assoc,mul_assoc,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,coeff_C_mul,
    h₁,coeff_X_mul,← h₁,h₂,coeff_X_mul]

end
end Saxton
