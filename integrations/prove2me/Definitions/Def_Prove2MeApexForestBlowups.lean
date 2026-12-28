import Mathlib

namespace Prove2MeApexForestBlowups

def CliqueMinor {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ B : Fin r → Set (Fin n), (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

def ApexForest {q : ℕ} (H : SimpleGraph (Fin q)) : Prop :=
  ∃ a : Fin q, (H.induce {i | i ≠ a}).IsAcyclic

def InBlowup {n q : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin q)) (b : ℕ) : Prop :=
  ∃ f : Fin n → Fin q, (∀ i, (Finset.univ.filter fun v => f v = i).card ≤ b) ∧
    ∀ x y, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y)

end Prove2MeApexForestBlowups
