import Definitions.Def_Prove2MeDensityRepair

open Filter
open scoped Topology Pointwise

open Prove2MeDensityRepair

theorem Prove2MeDensityRepair.sumset_stability (α β ε : ℝ) (ha : 0 < α) (hb : 0 < β)
    (hs : α + β < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A B : Set ℕ) (N : ℕ → ℕ) (γ : ℝ),
      0 ∉ A → 0 ∉ B → denseResidues B → Tendsto N atTop atTop →
      Tendsto (freq A) atTop (𝓝 α) → Tendsto (freq B) atTop (𝓝 β) →
      Tendsto (freq (A + B) ∘ N) atTop (𝓝 γ) → α + β ≤ γ → γ ≤ α + β + δ →
      ∃ (U V : Set ℕ) (φ : ℕ → ℕ) (u v : ℝ), 0 ∉ U ∧ 0 ∉ V ∧ StrictMono φ ∧
        Tendsto (freq U) atTop (𝓝 α) ∧ Tendsto (freq V) atTop (𝓝 β) ∧
        Tendsto (freq (U + V)) atTop (𝓝 (α + β)) ∧
        Tendsto (freq (diffSet A U) ∘ N ∘ φ) atTop (𝓝 u) ∧ u ≤ ε ∧
        Tendsto (freq (diffSet B V) ∘ N ∘ φ) atTop (𝓝 v) ∧ v ≤ ε := by sorry
