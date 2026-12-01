import Definitions.Def_Prove2MeCompleteGraphWildNumber

open Prove2MeCompleteGraphWildNumber

open scoped BigOperators

theorem Prove2MeCompleteGraphWildNumber.large_complete_graphs (n : ℕ) (hn : 155 ≤ n) (c : CompleteEdge n → Fin (colors n)) (hc : Proper c) :
    IsLeast {j | ∃ W : Set (Sym2 (Fin n)), W ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet ∧
      ColorConnecting c W ∧ j=Set.ncard W} (4*((n+1)/2)/3) := by sorry
