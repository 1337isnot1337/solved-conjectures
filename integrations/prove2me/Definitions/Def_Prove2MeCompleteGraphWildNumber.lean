import Mathlib

namespace Prove2MeCompleteGraphWildNumber

abbrev CompleteEdge (n : ℕ) := (⊤ : SimpleGraph (Fin n)).edgeSet
def colors (n : ℕ) : ℕ := if n%2=0 then n-1 else n

def Proper {n : ℕ} (c : CompleteEdge n → Fin (colors n)) : Prop :=
  ∀ e f, e ≠ f → (∃ v : Fin n, v ∈ e.val ∧ v ∈ f.val) → c e ≠ c f

def ColorConnecting {n : ℕ} (c : CompleteEdge n → Fin (colors n)) (W : Set (Sym2 (Fin n))) : Prop :=
  ∀ i : Fin (colors n), (SimpleGraph.fromEdgeSet
    (W ∪ {e | ∃ f : CompleteEdge n, f.val=e ∧ c f=i})).Connected

end Prove2MeCompleteGraphWildNumber
