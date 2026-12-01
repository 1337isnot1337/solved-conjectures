import Mathlib

namespace Prove2MeShiftedProducts

def Positive (S : Set ℕ) : Prop := S ⊆ Set.Ioi 0

def AtLeastTwo (S : Set ℕ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a ≠ b

def TotallyPrimitive (S : Set ℕ) : Prop :=
  ∀ T : Set ℕ, Positive T → ((S \ T) ∪ (T \ S)).Finite →
    ¬ ∃ A B : Set ℕ, Positive A ∧ Positive B ∧ AtLeastTwo A ∧ AtLeastTwo B ∧
      T = {m | ∃ a ∈ A, ∃ b ∈ B, m = a * b}


def shiftedProducts (k l : ℕ) : Set ℕ :=
  {n | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x^k * y^l + 1}

end Prove2MeShiftedProducts
