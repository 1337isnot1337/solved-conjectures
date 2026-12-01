import Definitions.Def_Prove2MeSixSpeedSpectrum

open Prove2MeSixSpeedSpectrum

open scoped BigOperators

theorem Prove2MeSixSpeedSpectrum.exact_value_spectrum (x : ℝ) :
    BelowSpectrum 6 x ↔ (∃ p : ℕ, 7 ≤ p ∧ (p%6=1 ∨ p%6=5) ∧ x=((p : ℝ)-1)/(6*(p : ℝ))) := by sorry
