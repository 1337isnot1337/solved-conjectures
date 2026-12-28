import Definitions.Def_Prove2MeBadDigitFrequencies

open Prove2MeBadDigitFrequencies

theorem Prove2MeBadDigitFrequencies.dimension (b : ℕ) (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    dimH {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ Frequencies b p x ∧
      ∃ c : ℝ, 0 < c ∧ Bad c x} =
    ENNReal.ofReal ((-∑ i, p i * Real.log (p i)) / Real.log b) := by sorry
