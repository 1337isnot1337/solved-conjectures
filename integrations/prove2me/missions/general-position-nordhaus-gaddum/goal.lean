import Definitions.Def_Prove2MeIndependentGeneralPosition

open Prove2MeIndependentGeneralPosition

open scoped BigOperators

theorem Prove2MeIndependentGeneralPosition.sum_and_product (n : ℕ) (G : SimpleGraph (Fin n)) :
    gamma G + gamma Gᶜ ≤ n + 1 ∧ 4 * gamma G * gamma Gᶜ ≤ (n + 1)^2 := by sorry
