import Definitions.Def_Prove2MeErdosHanani

open Prove2MeErdosHanani

theorem Prove2MeErdosHanani.problem_four_counterexample :
    ∃ (a : ℕ → ℝ) (n : ℕ → ℕ), IsLSeries 1 a n ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun i : ℕ => (n (i + 1) : ℝ) - (n i : ℝ))
        (fun i : ℕ => Real.rpow (n i : ℝ) (9 / 16)) ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun i : ℕ => a (n i))
        (fun i : ℕ => Real.rpow (n i : ℝ) (7 / 16)) ∧
      cesaroAttainable a = Set.range (fun z : ℤ => 2 * (z : ℝ)) := by sorry
