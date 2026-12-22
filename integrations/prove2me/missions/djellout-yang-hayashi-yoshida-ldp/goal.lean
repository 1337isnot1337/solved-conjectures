import Definitions.Def_Prove2MeTwoGapVariance

open scoped Classical
open Filter Topology

open Prove2MeTwoGapVariance

theorem Prove2MeTwoGapVariance.rayleigh (ρ b t : ℝ) (hl : -1 < ρ) (hr : ρ < 1)
    (hb : 0 < b) (ht : 0 < t) :
    ∃ x : Coords, normSq x = 1 ∧
      ((1+ρ) + t + ρ/(1+ρ)*t^2) / (1 + t/(2*(1+ρ))) ≤ 2 * form ρ b t x := by sorry
