import Definitions.Def_Prove2MeHegartyEssential

open Filter
open scoped Topology

open Prove2MeHegartyEssential

theorem Prove2MeHegartyEssential.essential_asymptotic (k : ℕ) (hk : 2 ≤ k) :
    ∃ E : ℕ → ℕ, (∀ᶠ h in atTop, IsGreatest (counts h k) (E h)) ∧
    Tendsto (fun h : ℕ => (E h : ℝ) /
      ((h : ℝ) ^ k / Real.log h) ^ (1 / ((k : ℝ) + 1))) atTop
      (𝓝 (ratio k ^ (-(k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) /
        (k : ℝ) ^ 2 * (k : ℝ) ^ (1 / ((k : ℝ) + 1)))) := by sorry
