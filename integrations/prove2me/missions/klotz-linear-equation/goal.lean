import Definitions.Def_Prove2MeKlotzApproximation

open Prove2MeKlotzApproximation

theorem Prove2MeKlotzApproximation.density_approximation (k : ℕ) (hk : 1 ≤ k) (c : Fin k → ℤ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Set ℕ, solutionFree c A ∧ ∃ d : ℝ,
      Filter.Tendsto (fun N : ℕ => harmonic A N / Real.log N)
        Filter.atTop (nhds d) ∧
      Filter.limsup (fun N : ℕ => optimum c N / Real.log N) Filter.atTop ≤ d + ε := by sorry
