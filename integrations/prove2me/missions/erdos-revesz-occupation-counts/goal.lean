import Definitions.Def_Prove2MeErdosReveszOccupation

open Filter Prove2MeErdosReveszOccupation
open scoped Topology

theorem Prove2MeErdosReveszOccupation.simultaneous_comparison_and_site_limsup :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂fairBits,
      (∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
        let b : ℝ := onceCrossedEdges ω n
        let w := (1 + Real.log (k : ℝ)) * Real.log ((n : ℝ) + 2)
        |(siteCount ω n k : ℝ) - b / 2| ≤ C * (Real.sqrt (b * w) + w)) ∧
      (∀ R : ℕ → ℕ, (∀ n : ℕ, 1 ≤ R n) →
        Tendsto (fun n : ℕ => Real.log (R n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ R n →
          |scaledSiteCount ω n k - scaledSiteCount ω n 1| < ε) ∧
        (∀ r : ℕ → ℕ, (∀ n : ℕ, 2 ≤ r n ∧ r n ≤ R n) →
          ∀ ε : ℝ, 0 < ε →
            (∀ᶠ n : ℕ in atTop, scaledSiteCount ω n (r n) < (1 : ℝ) / 16 + ε) ∧
            (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
              (1 : ℝ) / 16 - ε < scaledSiteCount ω n (r n)))) := by sorry
