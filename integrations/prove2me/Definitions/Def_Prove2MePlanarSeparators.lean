import Mathlib

namespace Prove2MePlanarSeparators

def CliqueMinor {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ B : Fin r → Set (Fin n), (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ CliqueMinor G 5 ∧
  ¬ ∃ B : Fin 6 → Set (Fin n), (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, i.val < 3 → 3 ≤ j.val → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

def Along {n : ℕ} (G : SimpleGraph (Fin n)) (D : Set (Fin n))
    (f : ℕ → Fin n) (k : ℕ) : Prop :=
  (∀ i ≤ k, f i ∉ D) ∧ ∀ i < k, G.Adj (f i) (f (i+1))

def Shortest {n : ℕ} (G : SimpleGraph (Fin n)) (D P : Set (Fin n)) : Prop :=
  ∃ (f : ℕ → Fin n) (k : ℕ), Along G D f k ∧ P = f '' Set.Iic k ∧
    ∀ (g : ℕ → Fin n) (l : ℕ), Along G D g l → g 0 = f 0 → g l = f k → k ≤ l

end Prove2MePlanarSeparators
