import Definitions.Def_Prove2MeCyclicDeltaTrees

open Prove2MeCyclicDeltaTrees

open scoped BigOperators

theorem Prove2MeCyclicDeltaTrees.fixed_map_count (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (p : Fin k → ℕ)
    (f : Fin (k-1) → Fin r) :
    treeCount p f = profileCount p (r-1) := by sorry
