import Mathlib

namespace Prove2MeShiftedPowerPerturbations

def Positive (S : Set ℕ) : Prop := S ⊆ Set.Ioi 0

def AtLeastTwo (S : Set ℕ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a ≠ b

def TotallyPrimitive (S : Set ℕ) : Prop :=
  ∀ T : Set ℕ, Positive T → ((S \ T) ∪ (T \ S)).Finite →
    ¬ ∃ A B : Set ℕ, Positive A ∧ Positive B ∧ AtLeastTwo A ∧ AtLeastTwo B ∧
      T = {m | ∃ a ∈ A, ∃ b ∈ B, m = a * b}

noncomputable def countThrough (S : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun m => m ∈ S)).card

def shiftedPowers (k : ℕ) (c : ℤ) : Set ℕ :=
  {n | 0 < n ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = (m : ℤ)^k + c}

end Prove2MeShiftedPowerPerturbations
