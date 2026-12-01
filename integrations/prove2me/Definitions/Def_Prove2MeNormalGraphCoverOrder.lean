import Mathlib

namespace Prove2MeNormalGraphCoverOrder

def HasNormalCover {n : ℕ} (c s : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ C S : Finset (Finset (Fin n)),
    (∀ x : Fin n, (∃ A ∈ C, x ∈ A) ∧ ∃ B ∈ S, x ∈ B) ∧
    (∀ A ∈ C, A.card ≤ c ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧
    (∀ B ∈ S, B.card ≤ s ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
    ∀ A ∈ C, ∀ B ∈ S, ∃ x, x ∈ A ∧ x ∈ B

def growth (c b : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 c, b^i

end Prove2MeNormalGraphCoverOrder
