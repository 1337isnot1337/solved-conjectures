import Mathlib

namespace Prove2MeSteinerSailSupersaturation

def SteinerSystem {n : ℕ} (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ blocks, B.card = 3) ∧
  ∀ x y : Fin n, x ≠ y → ∃! B : Finset (Fin n), B ∈ blocks ∧ x ∈ B ∧ y ∈ B

noncomputable def sailCount {n : ℕ} (blocks : Finset (Finset (Fin n)))
    (color : Finset (Fin n) → Bool) : ℕ := by
  classical
  exact ∑ p : Fin n, (blocks.filter (fun B => p ∉ B ∧
    ∀ q ∈ B, ∃ C ∈ blocks, p ∈ C ∧ q ∈ C ∧ color C = color B)).card

end Prove2MeSteinerSailSupersaturation
