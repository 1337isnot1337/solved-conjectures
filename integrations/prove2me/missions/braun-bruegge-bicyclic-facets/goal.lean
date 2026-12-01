import Definitions.Def_Prove2MeBraunBrueggeMaximum

open Prove2MeBraunBrueggeMaximum

open scoped BigOperators

theorem Prove2MeBraunBrueggeMaximum.global_maximum (n : ℕ) (_hn : 4 ≤ n) :
    (∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = n+1 →
      facetCount G ≤ benchmark (n+1)) ∧
    (∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = n+1 ∧
      facetCount G = benchmark (n+1)) := by sorry
