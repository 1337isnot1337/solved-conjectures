import Definitions.Def_Prove2MeErdosPrefixPowers

open Prove2MeErdosPrefixPowers

theorem Prove2MeErdosPrefixPowers.aggregate_prefix_bound
    (z : ℕ → ℂ) (hz : IsUnitSequence z) (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) <
      ∑ k ∈ Finset.Icc 1 n, prefixSup z k := by sorry
