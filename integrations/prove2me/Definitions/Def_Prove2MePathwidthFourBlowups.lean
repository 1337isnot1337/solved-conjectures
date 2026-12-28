import Mathlib

namespace Prove2MePathwidthFourBlowups

def CliqueMinor {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ B : Fin r → Set (Fin n), (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

def PathWidthLE {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (q : ℕ) (B : Fin (q+1) → Finset V),
    (∀ i, (B i).card ≤ k + 1) ∧ (∀ x, ∃ i, x ∈ B i) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i) ∧
    ∀ i j l, i ≤ j → j ≤ l → ∀ x, x ∈ B i → x ∈ B l → x ∈ B j

def InBlowup {n q : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin q)) (b : ℕ) : Prop :=
  ∃ f : Fin n → Fin q, (∀ i, (Finset.univ.filter fun v => f v = i).card ≤ b) ∧
    ∀ x y, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y)

end Prove2MePathwidthFourBlowups
