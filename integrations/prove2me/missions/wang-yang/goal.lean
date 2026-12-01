import Definitions.Def_Prove2MeWangYangXiFixedIndexOscillation

open Prove2MeWangYangXiFixedIndexOscillation

open scoped BigOperators

theorem Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation (n : ℕ) :
    {r : ℕ | 0 < signedDifference n r}.Infinite ∧
    {r : ℕ | signedDifference n r < 0}.Infinite := by sorry
