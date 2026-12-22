import Conjectures.SaxtonRestricted
import Mathlib.Data.Fintype.Sum

namespace Saxton.Sharp
open Finset
noncomputable section

open MvPolynomial
variable {K I : Type} [Field K] {k : ℕ}

abbrev Twin (k : ℕ) := Fin k ⊕ Fin k

def exampleMatrix (K : Type) [Field K] (k : ℕ) : Twin k → Twin k → K
  | .inl i, .inl j => if j = i then 1 else 0
  | .inl i, .inr j => if j = i then 1 else 0
  | .inr i, .inl j => if j = i then 1 else 0
  | .inr i, .inr j => if j = i then -1 else 0

theorem two_rows (K : Type) [Field K] (i : Fin k) :
    col (flip (exampleMatrix K k)) univ (.inl i) *
      col (flip (exampleMatrix K k)) univ (.inr i) =
      (X (.inl i) : MvPolynomial (Twin k) K)^2 - X (.inr i)^2 := by
  simp [col,Fintype.sum_sum_type,flip,exampleMatrix,apply_ite,ite_mul]
  ring

theorem kill_square [DecidableEq I] (B : Finset I) (i : I) (P : MvPolynomial I K) :
    (X i ^ 2 * P).coeff (target (fun _ => 1) B) = 0 := by
  have h : ¬ Finsupp.single i 2 ≤ target (fun _ => 1) B := by
    rw [Finsupp.single_le_iff,target_apply]
    split <;> decide
  rw [X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right h]

theorem cancel_pair (K : Type) [Field K] {i : Fin k} {R B : Finset (Twin k)}
    (hl : Sum.inl i ∈ R) (hr : Sum.inr i ∈ R) :
    weight (flip (exampleMatrix K k)) (fun _ => 1) B R = 0 := by
  rw [← discard_rows (subset_univ B),product,← mul_prod_erase _ _ hl]
  have hr' : Sum.inr i ∈ R.erase (.inl i) := mem_erase.mpr ⟨by simp,hr⟩
  rw [← mul_prod_erase (R.erase (.inl i)) _ hr',← mul_assoc,two_rows,sub_mul,
    coeff_sub,kill_square,kill_square,sub_zero]

end
end Saxton.Sharp
