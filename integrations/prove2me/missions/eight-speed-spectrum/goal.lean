import Definitions.Def_Prove2MeEightSpeedSpectrum

open Prove2MeEightSpeedSpectrum

open scoped BigOperators

theorem Prove2MeEightSpeedSpectrum.exact_value_spectrum (x : ℝ) :
    BelowSpectrum 8 x ↔ (∃ s : ℕ, 0 < s ∧ x=(s : ℝ)/(8*(s : ℝ)+1)) := by sorry
