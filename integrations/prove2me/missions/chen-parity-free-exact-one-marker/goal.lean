import Definitions.Def_Prove2MePrescribedPairCongestion

open Prove2MePrescribedPairCongestion

open scoped BigOperators

theorem Prove2MePrescribedPairCongestion.packing_or_cover (t : ℕ) (ht : 1 ≤ t) :
  ∃ bound : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (d : Demand n k),
    (∃ I : Fin t ↪ Fin k, ∃ P : ∀ j, Route G d (I j),
      ∀ v : Fin n, congestion P v ≤ 2) ∨
    ∃ S : Finset (Fin n), S.card ≤ bound ∧
      ∀ (i : Fin k) (p : Route G d i), ∃ v ∈ S, v ∈ p.walk.support := by sorry
