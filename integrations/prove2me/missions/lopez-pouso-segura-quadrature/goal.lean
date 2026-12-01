import Definitions.Def_Prove2MeLopezPousoSeguraNodes

open Prove2MeLopezPousoSeguraNodes

open scoped BigOperators

theorem Prove2MeLopezPousoSeguraNodes.two_node_counterexamples :
    ∃ x : Fin 2 → ℝ, Nodes x ∧ secondary x 1 ≠ 0 ∧
      1-(boundary x 1)^2 ≠ 0 ∧
      Real.pi^2/75 < x 1/secondary x 1-1 ∧
      x 1/secondary x 1 = partialMoment x 1/(1-(boundary x 1)^2) := by sorry
