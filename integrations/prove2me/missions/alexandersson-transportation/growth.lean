import Definitions.Def_Prove2MeAlexanderssonTransportation

open Prove2MeAlexanderssonTransportation

open scoped BigOperators

theorem Prove2MeAlexanderssonTransportation.growth :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 2 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      c*Real.sqrt ((m : ℝ)*Real.log m) ≤ (nonrealMultiplicity (hStar m) : ℝ) := by sorry
