import Mathlib

namespace Prove2MeStarMatching

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Allowed {n : ℕ} (s q : ℕ) (F : Family n) : Prop :=
  (∀ A ∈ F, A.card = 3) ∧
  (∀ M : Family n, M ⊆ F → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
    M.card ≤ s) ∧
  ∀ (x : Fin n) (L : Finset (Fin n)), x ∉ L → L.card = q+1 →
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ ({x, a, b} : Finset (Fin n)) ∉ F

end Prove2MeStarMatching
