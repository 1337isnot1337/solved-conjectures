import Conjectures.SplittingRichSets.Rich
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Combinatorially rich preimages under rational matrices: definitions

`SplittingRichSets.IsCR` is the array definition of combinatorially rich (CR) sets in a commutative
additive semigroup, and `SplittingRichSets.shiftSum a f H` is the element `a + ∑ t ∈ H, f t`.
The positive integers are the type `ℕ+`.
-/

open Matrix

namespace EssentialCrMatrixPreimages

export SplittingRichSets (IsCR RowBound shiftSum)

section Ultrafilter

variable {G : Type*} [AddCommSemigroup G]

attribute [local instance] Ultrafilter.add

/-- `B` belongs to an additive idempotent ultrafilter all of whose members belong to `L`. -/
def Essential (L : Set G → Prop) (B : Set G) : Prop :=
  ∃ p : Ultrafilter G, p + p = p ∧ B ∈ p ∧ ∀ D ∈ p, L D

/-- `B` is essential CR: it belongs to an additive idempotent ultrafilter all of whose members are
CR. -/
def IsEssentialCR (B : Set G) : Prop := Essential IsCR B

/-- `B` is a J-set: every array with `k` columns and infinitely many rows has a finite nonempty set
of rows whose column sums all land in `B` after a common shift. -/
def IsJSet (B : Set G) : Prop :=
  ∀ k, 1 ≤ k → ∀ x : ℕ → Fin k → G, ∃ (a : G) (H : Finset ℕ), H.Nonempty ∧
    ∀ j, shiftSum a (fun t => x t j) H ∈ B

/-- `B` is a C-set: it belongs to an additive idempotent ultrafilter all of whose members are
J-sets. -/
def IsCSet (B : Set G) : Prop := Essential IsJSet B

end Ultrafilter

variable {ι κ : Type*} [Fintype κ]

/-- The vectors `x` of positive integers such that all entries of `A x` belong to `C`. -/
def solPNat (A : Matrix ι κ ℚ) (C : Set ℕ+) : Set (κ → ℕ+) :=
  {x | ∀ i, ∃ c ∈ C, (A *ᵥ fun j => ((x j : ℕ) : ℚ)) i = ((c : ℕ) : ℚ)}

/-- The vectors `x` of integers such that all entries of `A x` belong to `C`. -/
def solInt (A : Matrix ι κ ℚ) (C : Set ℤ) : Set (κ → ℤ) :=
  {x | ∀ i, ∃ c ∈ C, (A *ᵥ fun j => (x j : ℚ)) i = (c : ℚ)}

/-- `A` is image partition regular over the positive integers: in every finite colouring there is
a colour class that contains all entries of `A x` for some vector `x` of positive integers. -/
def ImagePartitionRegular (A : Matrix ι κ ℚ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ+ → Fin r), ∃ a, (solPNat A (χ ⁻¹' {a})).Nonempty

/-- The matrix of the forms `x`, `y`, `x + y`. -/
def schur : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 1, 1]

end EssentialCrMatrixPreimages
