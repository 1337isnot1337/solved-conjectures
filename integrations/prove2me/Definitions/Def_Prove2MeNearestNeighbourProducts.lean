import Mathlib

namespace Prove2MeNearestNeighbourProducts

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Decomposition {V : Type} {q : ℕ} (G : SimpleGraph V) (T : SimpleGraph (Fin q))
    (B : Fin q → Finset V) : Prop :=
  T.IsTree ∧
  (∀ v : V, (T.induce {i | v ∈ B i}).Connected) ∧
  ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i

def TreeWidthLE {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (B : Fin q → Finset V),
    Decomposition G T B ∧ ∀ i, (B i).card ≤ k + 1

def Nearest {n d : ℕ} (k : ℕ) (p : Fin n → Space d) (N : Fin n → Finset (Fin n)) : Prop :=
  ∀ i, i ∉ N i ∧ (N i).card = k ∧
    ∀ j ∈ N i, ∀ l, l ≠ i → l ∉ N i → dist (p i) (p j) ≤ dist (p i) (p l)

end Prove2MeNearestNeighbourProducts
