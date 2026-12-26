import Definitions.Def_Prove2MeErdosRenyiSingularRadii

open Filter Prove2MeErdosRenyiSingularRadii
open scoped Topology

theorem Prove2MeErdosRenyiSingularRadii.one_singular_radius
    (η : ℝ) (hη : 1 < η) :
    ∃ (n : ℕ → ℕ) (G : ℂ → ℂ),
      n 0 = 0 ∧ StrictMono n ∧
      (∀ k : ℕ, η ^ (k + 1) < (n (k + 1) : ℝ) - (n k : ℝ)) ∧
      Tendsto (fun k : ℕ => Real.rpow (n (k + 1) : ℝ) (1 / ((k : ℝ) + 1))) atTop (𝓝 η) ∧
      Tendsto (gapRootInf n) atTop (𝓝 η) ∧
      (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => harmonicTerm n k z) (G z)) ∧
      (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ‖z‖ ≤ 1 ∧ z ≠ 1) →
        TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, harmonicTerm n k z) G atTop K) ∧
      AnalyticOnNhd ℂ G {z : ℂ | ‖z‖ < 1} ∧
      (∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖G z‖) ∧
      ∀ ξ : ℂ, IsSingularRadius G ξ ↔ ξ = 1 := by sorry
