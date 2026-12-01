import Definitions.Def_Prove2MeVishnyakovaWeightedRootDisk

open Prove2MeVishnyakovaWeightedRootDisk

open scoped BigOperators

theorem Prove2MeVishnyakovaWeightedRootDisk.disk_bound (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 0 < b)
    (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (z : ℂ) (hz : (interpolation b a).eval z = 0) :
    ‖z + (b : ℂ) / 2‖ ≤ (n : ℝ) - 1 + b / 2 := by sorry
