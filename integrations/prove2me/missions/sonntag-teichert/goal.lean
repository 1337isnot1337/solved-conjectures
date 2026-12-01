import Definitions.Def_Prove2MeTournamentDominationConnectivity

open Prove2MeTournamentDominationConnectivity

open scoped BigOperators

theorem Prove2MeTournamentDominationConnectivity.incident_vertices_connected (n : ℕ) (A : Fin n → Fin n → Prop) (h : Tournament A) :
    ∀ x y : Fin n,
      (∃ S : Finset (Fin n), MinimalDominating A S ∧ x ∈ S) →
      (∃ T : Finset (Fin n), MinimalDominating A T ∧ y ∈ T) →
      Relation.ReflTransGen (CoOccur A) x y := by sorry
