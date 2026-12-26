import Definitions.Def_Prove2MeErdosHajnalOrdinalPentagon

open Prove2MeErdosHajnalOrdinalPentagon

theorem Prove2MeErdosHajnalOrdinalPentagon.radius_three_and_odd_cycles :
    ∀ G : SimpleGraph Vertex,
      ((∀ v : Vertex, FinitelyColorableRadiusThreeBall G v) → HasFullIndependentSet G) ∧
      (∀ m : ℕ, 7 ≤ m → Odd m → HasFullIndependentSet G ∨ HasCycleOfLength G m) := by sorry
