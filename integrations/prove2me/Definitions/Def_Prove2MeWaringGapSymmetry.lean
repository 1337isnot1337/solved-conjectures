import Mathlib

namespace Prove2MeWaringGapSymmetry

def Represents (e j n : ℕ) : Prop :=
  ∃ terms : List ℕ, terms.length=j ∧ (∀ m ∈ terms, 0 < m) ∧
    (terms.map fun m => m^e).sum=j+n

def Stabilizes (e : ℕ) (B : List ℕ) : Prop :=
  ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ n, n ∈ B ↔ (0 < n ∧ ¬ Represents e j n)

end Prove2MeWaringGapSymmetry
