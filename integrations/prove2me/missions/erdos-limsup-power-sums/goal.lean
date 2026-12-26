import Definitions.Def_Prove2MeErdosPrefixPowers

open Filter Prove2MeErdosPrefixPowers
open scoped ENNReal Topology

theorem Prove2MeErdosPrefixPowers.sharp_limsup_extrema :
    (∀ q : ℕ, 2 ≤ q →
      IsLeast {s : ℝ≥0∞ | ∃ z : ℕ → ℂ, IsUnitSequence z ∧
        s = ∑ k ∈ Finset.Ico 1 q,
          ENNReal.ofReal (1 - (k : ℝ) / (q : ℝ)) * prefixLimsup z k}
        (ENNReal.ofReal ((∑ r ∈ Finset.Ico 1 q,
          1 / Real.sin (Real.pi * (r : ℝ) / (q : ℝ))) / 4))) ∧
    Tendsto (fun n : ℕ =>
      sInf {s : ℝ≥0∞ | ∃ z : ℕ → ℂ, IsUnitSequence z ∧
        s = ∑ k ∈ Finset.Icc 1 n, prefixLimsup z k} /
        ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi)))) := by sorry
