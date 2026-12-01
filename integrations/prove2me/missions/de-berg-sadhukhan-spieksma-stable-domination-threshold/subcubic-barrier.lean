import Definitions.Def_Prove2MeStableDominationThreshold

open Prove2MeStableDominationThreshold

open scoped BigOperators

theorem Prove2MeStableDominationThreshold.subcubic_barrier :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)), BoundedDegree G 3 → G.IsBipartite →
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ (1+ε)*optimum G) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n+1 ∧ ∃ G : SimpleGraph (Fin (n+1)),
        BoundedDegree G 3 ∧ G.IsBipartite ∧ c*((n+1 : ℕ) : ℝ) ≤ (recourse S G : ℝ) := by sorry
