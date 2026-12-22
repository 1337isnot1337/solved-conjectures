import Definitions.Def_Prove2MeMinimalDistinctCovers

open Filter
open scoped Topology

open Prove2MeMinimalDistinctCovers

theorem Prove2MeMinimalDistinctCovers.sharp_limits :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) ∧
    Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2)) := by sorry
