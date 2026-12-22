import Definitions.Def_Prove2MeReciprocalGrowth

open scoped Classical
open Filter Topology

open Prove2MeReciprocalGrowth

theorem Prove2MeReciprocalGrowth.large_mass :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ i j k : ℕ, i + 2 ≤ j → (∑ t ∈ Finset.Ico i j, a t) ≠ a k) ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ x : ℝ in atTop,
        c * (Real.log (Real.log x))^2 ≤ mass a x ∧
        mass a x ≤ C * (Real.log (Real.log x))^2 := by sorry
