import Definitions.Def_Prove2MeAdjacencyNordhausGaddum

open Prove2MeAdjacencyNordhausGaddum

open scoped BigOperators

theorem Prove2MeAdjacencyNordhausGaddum.sharp_bound (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    secondLargest hn G + secondLargest hn Gᶜ ≤ target n ∧
    (secondLargest hn G + secondLargest hn Gᶜ = target n ↔ BalancedPathBlowup G) := by sorry
