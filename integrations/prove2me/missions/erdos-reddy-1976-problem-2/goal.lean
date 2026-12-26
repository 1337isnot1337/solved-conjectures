import Definitions.Def_Prove2MeErdosReddyReciprocal

open Filter Prove2MeErdosReddyReciprocal
open scoped Topology

theorem Prove2MeErdosReddyReciprocal.exact_root_limit (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ u : ℝ, IsBetaMedian ρ u ∧ rootRate u ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (τ : ℝ) (a : ℕ → ℝ) (f : ℂ → ℂ),
        0 < τ → 0 < a 0 → (∀ k : ℕ, 0 ≤ a k) →
        (∀ z : ℂ, HasSum (fun k : ℕ => (a k : ℂ) * z ^ k) (f z)) →
        Tendsto (fun x : ℝ => Real.log (rayValue f x) / x ^ ρ) atTop (𝓝 τ) →
        Tendsto (fun n : ℕ => bestError f (n + 1) ^ (1 / ((n : ℝ) + 1)))
          atTop (𝓝 (rootRate u)) := by sorry
