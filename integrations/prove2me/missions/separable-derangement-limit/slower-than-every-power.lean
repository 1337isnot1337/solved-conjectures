import Definitions.Def_Prove2MeSeparableDerangements

open Prove2MeSeparableDerangements

open scoped BigOperators

theorem Prove2MeSeparableDerangements.slower_than_every_power (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ)^ε * proportion n) Filter.atTop Filter.atTop := by sorry
