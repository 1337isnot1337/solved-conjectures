import Definitions.Def_Prove2MeDistanceGraphGap7

open Prove2MeDistanceGraphGap7

open scoped BigOperators

theorem Prove2MeDistanceGraphGap7.infinite_disagreement (k : ℕ) (_hk : 50 ≤ k) (_hr : k % 9 = 5) :
    (4*(k : ℝ)-2)/(9*((k : ℝ)+1)) - packing k 7 =
      ((k : ℝ)-41)/(9*((k : ℝ)+1)*((k : ℝ)+8)) := by sorry
