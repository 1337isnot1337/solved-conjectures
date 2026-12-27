import Definitions.Def_Prove2MeErdosLovaszSimmonsStrausLineCrossings

open Prove2MeErdosLovaszSimmonsStrausLineCrossings

theorem Prove2MeErdosLovaszSimmonsStrausLineCrossings.line_crossings_thirds :
    ∀ n p d : ℕ, 1 ≤ n → 1 ≤ p → (d = 1 ∨ d = 2) →
    ∀ v : Fin n → ℝ × ℝ, InGeneralPosition v →
    ∀ E : Finset (Fin n × Fin n), (∀ e ∈ E, e.1 < e.2) →
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ i : Fin n, lineValue a b c (v i) ≠ 0) ∧
      3 * E.card ≤ (3 * p + d) * crossingCount v E a b c +
        equitablePairCost (3 * n) (6 * p + 2 * d) := by sorry
