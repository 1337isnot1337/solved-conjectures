import Definitions.Def_Prove2MeIntervalRieszCapacityRatios

open Prove2MeIntervalRieszCapacityRatios

open scoped BigOperators

theorem Prove2MeIntervalRieszCapacityRatios.sharp_ratio (K : Set ℝ) (hK : IsCompact K) (r s : ℝ)
    (hr : -1 < r) (hrs : r < s) (hs : s < 1) (hcap : 0 < capacity s K) :
    capacity r K / capacity s K ≤ unitRatio r s ∧
    (capacity r K / capacity s K = unitRatio r s ↔
      if 0 < s then ∃ a b : ℝ, a < b ∧ K = Set.Icc a b
      else ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ K ∧
        innerCapacity s (K \ Set.Icc a b) = 0) := by sorry
