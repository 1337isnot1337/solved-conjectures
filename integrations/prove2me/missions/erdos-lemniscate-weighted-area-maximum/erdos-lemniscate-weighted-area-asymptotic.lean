import Definitions.Def_Prove2MeErdosLemniscate

open Prove2MeErdosLemniscate

theorem Prove2MeErdosLemniscate.weighted_area_asymptotic :
    ∃ M : ℕ → ℝ,
      (∀ n : ℕ, 2 ≤ n →
        (∀ P : Polynomial ℂ, Admissible n P → HasIntegrableWeight P) ∧
        (weightedAreas n).Nonempty ∧ IsLUB (weightedAreas n) (M n)) ∧
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * (1 - M n / Real.pi) - Real.log (n : ℝ))
        Filter.atTop (nhds (3 * (1 - Real.log 2))) := by sorry
