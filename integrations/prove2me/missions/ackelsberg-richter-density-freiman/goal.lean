import Definitions.Def_Prove2MeDensityFreiman

open Filter
open scoped Topology Pointwise

open Prove2MeDensityFreiman

theorem Prove2MeDensityFreiman.separate_widths (K : ℝ) (hK : 1 ≤ K) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ (A : Set ℕ) (α : ℝ),
      0 ∉ A → 0 < α → K * α < 1 → Tendsto (freq A) atTop (𝓝 α) →
      liminf (freq (A + A)) atTop ≤ K * α →
      ∃ (s : ℕ) (θ ρ : Fin s → ℝ) (β : ℝ), s ≤ D ∧ (∀ i, 0 < ρ i) ∧
        A ⊆ bohr θ ρ ∧ Tendsto (freq (bohr θ ρ)) atTop (𝓝 β) ∧ β ≤ C * α := by sorry
