import Definitions.Def_Prove2MeOneStableDomination

open Prove2MeOneStableDomination

open scoped BigOperators

theorem Prove2MeOneStableDomination.one_stable_approximation :
    ∃ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)),
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ ratio (arrivalDegree G)*optimum G) ∧
      (∀ n (G : SimpleGraph (Fin (n+1))),
        lift (S n (previous G)) ⊆ S (n+1) G ∧ recourse S G ≤ 1) := by sorry
