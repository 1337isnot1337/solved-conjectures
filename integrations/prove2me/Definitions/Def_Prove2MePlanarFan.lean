import Mathlib

namespace Prove2MePlanarFan

def CliqueMinor {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ B : Fin r → Set (Fin n), (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ CliqueMinor G 5 ∧
  ¬ ∃ B : Fin 6 → Set (Fin n), (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, i.val < 3 → 3 ≤ j.val → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

def FanCover {n : ℕ} (G : SimpleGraph (Fin n)) (b : ℕ) : Prop :=
  ∃ f : Fin n → ℕ, (∀ i, (Finset.univ.filter fun v => f v = i).card ≤ b) ∧
    ∀ x y, G.Adj x y → f x = 0 ∨ f y = 0 ∨ Nat.dist (f x) (f y) ≤ 1

end Prove2MePlanarFan
