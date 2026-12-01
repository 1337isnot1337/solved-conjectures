import Definitions.Def_Prove2MeStableDominationThreshold

open Prove2MeStableDominationThreshold

open scoped BigOperators

theorem Prove2MeStableDominationThreshold.degree_two_scheme (ε : ℝ) (_hε : 0 < ε) :
    ∃ R : ℕ, ∃ S : Strategy, Approximates S 2 ε ∧
      ∀ n (G : SimpleGraph (Fin (n+1))), BoundedDegree G 2 → recourse S G ≤ R := by sorry
