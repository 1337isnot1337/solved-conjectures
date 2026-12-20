import Conjectures.ABSSProbIndep
import Conjectures.ABSSProbUnion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def BadFour (L Q : Finset G) :=
  ∃ T ⊆ L, T.card ≤ 4 ∧ T ≠ Q ∧ (∑ x ∈ T, x) = ∑ x ∈ Q, x

namespace Circuits

def Short (L : Finset G) (b : G) (T : Finset G) :=
  T ⊆ L ∧ T.card ≤ 7 ∧ ∑ x ∈ T, x = b

def Apart (F : Finset (Finset G)) : Prop := (↑F : Set (Finset G)).PairwiseDisjoint id

def Rare (L : Finset G) (a : ℝ) :=
  ∀ b : G, b ≠ 0 → ∀ F : Finset (Finset G), (∀ T ∈ F, Short L b T) →
    Apart F → (F.card:ℝ) < a

def MinimalSum (L : Finset G) (b : G) (T : Finset G) :=
  T ⊆ L ∧ (∑ x ∈ T, x) = b ∧ ∀ U ⊆ T, (∑ x ∈ U, x) = b → U = T

def reps (L : Finset G) (b : G) (k : ℕ) :=
  L.powerset.filter fun T => T.card ≤ k ∧ MinimalSum L b T

omit [DecidableEq G] in
theorem mem_reps {L T : Finset G} {k : ℕ} {b : G} :
    T ∈ reps L b k ↔ T.card ≤ k ∧ MinimalSum L b T := by
  rw [reps,mem_filter,mem_powerset]
  exact ⟨fun m => m.2,fun m => ⟨m.2.1,m⟩⟩

end Circuits
end
end FourierDim
