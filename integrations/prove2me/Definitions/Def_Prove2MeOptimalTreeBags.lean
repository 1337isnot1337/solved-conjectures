import Mathlib

namespace Prove2MeOptimalTreeBags

def Decomposition {V : Type} {q : ℕ} (G : SimpleGraph V) (T : SimpleGraph (Fin q))
    (B : Fin q → Finset V) : Prop :=
  T.IsTree ∧
  (∀ v : V, (T.induce {i | v ∈ B i}).Connected) ∧
  ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i

def TreeWidthLE {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (B : Fin q → Finset V),
    Decomposition G T B ∧ ∀ i, (B i).card ≤ k + 1

end Prove2MeOptimalTreeBags
