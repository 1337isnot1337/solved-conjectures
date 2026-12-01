import Definitions.Def_Prove2MeSteinerbergerFlatTorusLength

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

theorem Prove2MeSteinerbergerFlatTorusLength.unstable_length (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    let f := family m N
    (∃ x : Coordinates (m+2), ∃ v : Direction (m+2), Primitive v ∧
      Maximizes f x v ∧ |average f x v|=(m : ℝ)+Real.exp (-((N : ℝ)^2)) ∧
      length v=Real.sqrt (1+(N : ℝ)^2)) ∧
    (∀ x : Coordinates (m+2), ∀ v : Direction (m+2), Primitive v → Maximizes f x v →
      Real.sqrt (1+(N : ℝ)^2) ≤ length v) := by sorry
