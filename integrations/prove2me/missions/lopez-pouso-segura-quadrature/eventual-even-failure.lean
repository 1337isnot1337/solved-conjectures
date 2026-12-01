import Definitions.Def_Prove2MeLopezPousoSeguraNodes

open Prove2MeLopezPousoSeguraNodes

open scoped BigOperators

theorem Prove2MeLopezPousoSeguraNodes.eventual_even_failure :
    ∃ M : ℕ, ∀ m ≥ M, ∃ (x : Fin (2*m) → ℝ) (i : Fin (2*m)),
      Nodes x ∧ i.val=m ∧ 0 < x i ∧ secondary x i ≠ 0 ∧
      (∀ j, 0 < x j → x i ≤ x j) ∧
      Real.pi^2/(12*((2*m : ℕ)+ (1:ℝ)/2)^2) < x i/secondary x i-1 := by sorry
