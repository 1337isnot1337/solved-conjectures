import Definitions.Def_Prove2MeSteinerbergerFlatTorusLength

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

theorem Prove2MeSteinerbergerFlatTorusLength.exact_attainment (d : ℕ) (hd : 1 ≤ d) (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f) :
    ∃ x : Coordinates d, ∃ v : Direction d, Primitive v ∧ Maximizes f x v := by sorry
