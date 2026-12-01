import Definitions.Def_Prove2MeLaguerrePolyaCounterexample

open Prove2MeLaguerrePolyaCounterexample

open scoped BigOperators

theorem Prove2MeLaguerrePolyaCounterexample.full_counterexample :
    Differentiable ℂ phi ∧ phi 0 = 1 ∧ (∀ x : ℝ, (phi x).im = 0) ∧
    (∃ w : ℂ, quartic.eval w = 0 ∧ w.im ≠ 0) ∧
    (∃ a : Fin 4 → ℂ, (∏ i, (Polynomial.X + Polynomial.C (a i))) = quartic ∧
      ∀ (k : ℕ) (x : ℝ), (coefficient a k x).im = 0 ∧ 0 ≤ (coefficient a k x).re) ∧
    ¬ LaguerrePolya phi := by sorry
