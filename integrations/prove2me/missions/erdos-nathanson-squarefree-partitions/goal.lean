import Definitions.Def_Prove2MeErdosNathansonSquarefreePartitions

open Prove2MeErdosNathansonSquarefreePartitions

theorem Prove2MeErdosNathansonSquarefreePartitions.exists_oscillating_partition :
    ∃ A B : Set ℕ, Disjoint A B ∧ A ∪ B = positiveSquarefreeIntegers ∧
      ∀ F G : Set ℕ, F ⊆ A → G ⊆ B → F.Finite → G.Finite →
        (IsAsymptoticBasisOfOrderTwo ((A \ F) ∪ G) ↔ F.ncard ≤ G.ncard) ∧
        (IsAsymptoticBasisOfOrderTwo ((B \ G) ∪ F) ↔ G.ncard < F.ncard) := by sorry
