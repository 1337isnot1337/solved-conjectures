import Definitions.Def_Prove2MeBraunBrueggeTheta

open Prove2MeBraunBrueggeTheta

open scoped BigOperators

theorem Prove2MeBraunBrueggeTheta.theta_optimizer (n : ℕ) (_hn : 10 ≤ n) (length : Fin 3 → ℕ)
    (_hp : ∀ i, 0 < length i) (_hs : ∑ i, length i = n+1) :
    facetCount (thetaGraph length) ≤ facetCount (thetaGraph (optimalLengths n)) ∧
    (facetCount (thetaGraph length) = facetCount (thetaGraph (optimalLengths n)) ↔
      ∃ e : Equiv.Perm (Fin 3), length ∘ e = optimalLengths n) := by sorry
