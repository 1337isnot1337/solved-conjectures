import Definitions.Def_Prove2MeSevenSpeedSpectrum

open Prove2MeSevenSpeedSpectrum

open scoped BigOperators

theorem Prove2MeSevenSpeedSpectrum.exact_value_spectrum (x : ℝ) :
    BelowSpectrum 7 x ↔ (∃ s : ℕ, 0 < s ∧ x=(s : ℝ)/(7*(s : ℝ)+1)) ∨ x=3/23 ∨ x=5/37 ∨ x=9/65 := by sorry
