import Definitions.Def_Prove2MeMaTangMixedGroupThreshold

open Prove2MeMaTangMixedGroupThreshold

open scoped BigOperators

theorem Prove2MeMaTangMixedGroupThreshold.bounded_mixed_threshold :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      let N := 3*2^d
      |(threshold (Mixed d) : ℝ)-(log2 N+log2 (Real.log N))| ≤ C := by sorry
