import Definitions.Def_Prove2MeTriangleAreaRatio

open Prove2MeTriangleAreaRatio

theorem Prove2MeTriangleAreaRatio.sharp_ratio (n : ℕ) (hn : 6 ≤ n) :
    IsLeast {x : ℝ | ∃ S : Finset (ℝ × ℝ), S.card = n ∧ HasAreaRatio S x}
      (((n - 1) / 2 : ℕ) : ℝ) := by sorry
