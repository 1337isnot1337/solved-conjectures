import Definitions.Def_Prove2MeErdosWeakDelta

open Filter Prove2MeErdosWeakDelta
open scoped Topology

theorem Prove2MeErdosWeakDelta.sparse_uniform_lower_bound
    (k : ℕ → ℕ)
    (hlarge : Tendsto (fun n : ℕ => (k n : ℝ) / Real.logb 2 (n : ℝ)) atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => Real.logb 2 (k n : ℝ) / Real.logb 2 (n : ℝ))
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ F : Finset (Finset (Fin n)), IsAdmissible (k n) F ∧ F.Nonempty ∧
        (Real.sqrt 2 - ε) * Real.sqrt ((k n : ℝ) * Real.logb 2 (n : ℝ)) ≤
          Real.logb 2 (F.card : ℝ) := by sorry
