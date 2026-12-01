import Definitions.Def_Prove2MePrescribedParityCongestion

open Prove2MePrescribedParityCongestion

open scoped BigOperators

theorem Prove2MePrescribedParityCongestion.parity_packing_or_cover (t : ℕ) (ht : 1 ≤ t) :
    ∃ bound : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (d : Demand n k)
      (even : Fin k → Bool),
      (∃ I : Fin t ↪ Fin k, ∃ P : ∀ j, Route G d (I j),
        (∀ j, Eligible even (P j)) ∧ ∀ v : Fin n, congestion P v ≤ 2) ∨
      ∃ S : Finset (Fin n), S.card ≤ bound ∧
        ∀ (i : Fin k) (p : Route G d i), Eligible even p →
          ∃ v ∈ S, v ∈ p.walk.support := by sorry
