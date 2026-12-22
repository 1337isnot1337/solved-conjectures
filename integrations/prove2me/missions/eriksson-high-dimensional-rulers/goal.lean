import Definitions.Def_Prove2MeRulerLimits

open Filter
open scoped Topology

open Prove2MeRulerLimits

theorem Prove2MeRulerLimits.limit_and_rate (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => (marks d N : ℝ) / (N : ℝ) ^ ((d : ℝ) / 2))
      atTop (𝓝 c) ∧
      Real.sqrt 2 - c / (2 : ℝ) ^ ((d : ℝ) / 2) ∈
        Set.Icc 0 (Real.sqrt 2 * Real.exp (-(d : ℝ) / 7682400)) := by sorry
