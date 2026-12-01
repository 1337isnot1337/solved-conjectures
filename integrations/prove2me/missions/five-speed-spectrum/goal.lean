import Definitions.Def_Prove2MeFiveSpeedSpectrum

open Prove2MeFiveSpeedSpectrum

open scoped BigOperators

theorem Prove2MeFiveSpeedSpectrum.exact_value_spectrum (x : ℝ) :
    BelowSpectrum 5 x ↔ (∃ s : ℕ, 0 < s ∧ x=(s : ℝ)/(5*(s : ℝ)+1)) := by sorry
