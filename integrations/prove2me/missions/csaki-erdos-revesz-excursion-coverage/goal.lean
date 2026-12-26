import Definitions.Def_Prove2MeCsakiErdosReveszExcursionCoverage

open Filter MeasureTheory Prove2MeCsakiErdosReveszExcursionCoverage
open scoped Topology

theorem Prove2MeCsakiErdosReveszExcursionCoverage.excursion_coverage
    (f : ℕ → ℕ) (x : ℝ) (hx : 0 < x) :
    ∀ᵐ ω ∂drawLaw,
      ((∀ᶠ n : ℕ in atTop, (1 - x) * (n : ℝ) ≤ (coveredLength ω n (f n) : ℝ)) ↔
        1 ≤ x ∨ ((∀ᶠ n : ℕ in atTop, 0 < f n) ∧
          Summable (fun p : occupiedCells f => rankWeight x p.val.1))) ∧
      (Tendsto (fun n : ℕ => (coveredLength ω n (f n) : ℝ) / (n : ℝ)) atTop (𝓝 1) ↔
        ∀ c : ℝ, 0 < c → Summable (fun j : ℕ =>
          Real.exp (-c * (blockMinimum f j : ℝ)))) := by sorry
