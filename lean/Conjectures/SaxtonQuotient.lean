import Conjectures.SaxtonCancellation
import Conjectures.SaxtonSquarefree
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def squares (J K : Type) [Field K] : Ideal (MvPolynomial J K) :=
  Ideal.span (Set.range (fun j : J => (X j : MvPolynomial J K)^2))

def annihilated (K : Type) [Field K] (B : Finset J) : Ideal (MvPolynomial J K) where
  carrier := {f | ∀ P, (f * P).coeff (target (fun _ => 1) B) = 0}
  zero_mem' := fun P => by simp
  add_mem' := by
    intro f g hf hg P
    rw [add_mul]
    let m := target (fun _ => 1) B
    change (f * P).coeff m + (g * P).coeff m = 0
    exact (congrArg₂ (· + ·) (hf P) (hg P)).trans (zero_add 0)
  smul_mem' := by
    intro a f hf P
    rw [smul_eq_mul,mul_comm a,mul_assoc]
    exact hf _

omit [DecidableEq I] in
theorem squares_le (K : Type) [Field K] (B : Finset J) :
    squares J K ≤ annihilated K B := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩ P
  exact Sharp.kill_square B j P

/-- The equivalent quotient-ring statement (2) of the weighted conjecture. -/
theorem quotient [CharZero K] (hp : Positive a R) (h : Expands c a R D) :
    Ideal.Quotient.mk (squares J K) (rowPowers c a R D) ≠ 0 := by
  obtain ⟨B,_,_,hne⟩ := squarefree hp h
  intro he
  have hm := (squares_le K B) (Ideal.Quotient.eq_zero_iff_mem.mp he)
  exact hne (by simpa using hm 1)

end
end Saxton
