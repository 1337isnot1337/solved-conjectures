import Definitions.Def_Prove2MeVishnyakovaWeightedRootDisk

open Prove2MeVishnyakovaWeightedRootDisk

open scoped BigOperators

theorem Prove2MeVishnyakovaWeightedRootDisk.sharp_radius (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 0 < b) :
    ∃ (a : Fin n → ℝ) (z : ℂ), (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
      (interpolation b a).eval z = 0 ∧ ‖z‖ = (n : ℝ) - 1 + b := by sorry
