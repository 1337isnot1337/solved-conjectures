import Definitions.Def_Prove2MeGyarfasNearlyBipartiteFiniteReduction

open Prove2MeGyarfasNearlyBipartiteFiniteReduction

open scoped BigOperators

theorem Prove2MeGyarfasNearlyBipartiteFiniteReduction.small_counterexample_if_any :
    (∃ n : ℕ, ∃ G : SimpleGraph (Fin n), NearlyBipartite G ∧ ¬ DeleteFive G) →
    ∃ n : ℕ, n ≤ 330 ∧ ∃ G : SimpleGraph (Fin n), NearlyBipartite G ∧ ¬ DeleteFive G := by sorry
