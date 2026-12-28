import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Level algebras and their Hilbert functions

A standard graded algebra over a field `K` is a quotient of a polynomial ring in finitely many
variables by a homogeneous ideal. It is Artinian if it has finite dimension over `K`, and it is
level of socle degree `e` if the elements annihilated by all variables form exactly its graded
piece of degree `e`.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {σ : Type*}

/-- The graded piece of degree `j` of the quotient by `I`. -/
noncomputable def gradedPiece (I : Ideal (MvPolynomial σ K)) (j : ℕ) :
    Submodule K (MvPolynomial σ K ⧸ I) :=
  (homogeneousSubmodule σ K j).map (Ideal.Quotient.mkₐ K I).toLinearMap

/-- The Hilbert function of the quotient by `I`. -/
noncomputable def hilbertFunction (I : Ideal (MvPolynomial σ K)) (j : ℕ) : ℕ :=
  finrank K (gradedPiece I j)

/-- The socle: all elements annihilated by every variable. -/
def socle (I : Ideal (MvPolynomial σ K)) : Submodule K (MvPolynomial σ K ⧸ I) where
  carrier := {a | ∀ i, Ideal.Quotient.mk I (X i) * a = 0}
  zero_mem' i := mul_zero _
  add_mem' ha hb i := by rw [mul_add, ha i, hb i, add_zero]
  smul_mem' c a ha i := by rw [mul_smul_comm, ha i, smul_zero]

/-- The quotient by `I` is a standard graded Artinian level algebra of socle degree `e`. -/
structure IsLevelAlgebra (I : Ideal (MvPolynomial σ K)) (e : ℕ) : Prop where
  homogeneous : I.IsHomogeneous (homogeneousSubmodule σ K)
  artinian : Module.Finite K (MvPolynomial σ K ⧸ I)
  top_ne_bot : gradedPiece I e ≠ ⊥
  socle_eq : socle I = gradedPiece I e

/-- `h` is the Hilbert function of a level algebra of socle degree `e` over `K`. -/
def IsLevelHilbert (K : Type*) [Field K] (e : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)), IsLevelAlgebra I e ∧
    ∀ j, hilbertFunction I j = h j

/-- The finite vector `v` is the Hilbert function of a level algebra whose socle degree is the
position of the last entry of `v`. -/
def IsLevelVector (K : Type*) [Field K] (v : List ℕ) : Prop :=
  IsLevelHilbert K (v.length - 1) fun j => v.getD j 0

/-- Zanello's Interval Conjecture 1.1(i) over the field `K`, restricted to socle degree `e`: if two
level Hilbert functions agree outside degree `i`, then every integer between their values in degree
`i` also gives a level Hilbert function. -/
def IntervalProperty (K : Type*) [Field K] (e : ℕ) : Prop :=
  ∀ (h h' : ℕ → ℕ) (i : ℕ), IsLevelHilbert K e h → IsLevelHilbert K e h' →
    (∀ j, j ≠ i → h j = h' j) → ∀ m, h i ≤ m → m ≤ h' i →
      IsLevelHilbert K e (Function.update h i m)

end ZanelloLevelInterval
