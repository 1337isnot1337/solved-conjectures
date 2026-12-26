import Definitions.Def_Prove2MeErdosReveszCubeDeadlines

open Filter MeasureTheory Prove2MeErdosReveszCubeDeadlines
open scoped Topology

theorem Prove2MeErdosReveszCubeDeadlines.sharp_deadline_and_window_limits
    (d : ℕ) (hd : 3 ≤ d) :
    let μ := walkLaw d hd
    ∃ g aStar : ℝ, ∃ C I ρ : ℝ → ℝ,
      let A := fun s : ℝ => 2 * g * C s
      let a₀ := 2 * g * (2 : ℝ) ^ d
      let b := radiusScale d (A 0)
      0 < g ∧ HasSum (fun j : ℕ => (μ {ω | position ω j = 0}).toReal) g ∧
      0 < C 0 ∧ (∀ s : ℝ, 0 ≤ s → IsGLB (cubeEnergies d s) (C s)) ∧
      (d ≤ 4 → ¬ BddAbove (secantSlopes A)) ∧
      (5 ≤ d → a₀ < aStar ∧ IsLUB (secantSlopes A) aStar) ∧
      (∀ α : ℝ, α ≤ a₀ → ¬ BddAbove (dualValues A α)) ∧
      (∀ α : ℝ, a₀ < α → IsLUB (dualValues A α) (I α) ∧
        (I α = A 0 ↔ 5 ≤ d ∧ aStar ≤ α)) ∧
      ContinuousOn I (Set.Ioi a₀) ∧
      StrictAntiOn I {α | a₀ < α ∧ (d ≤ 4 ∨ α ≤ aStar)} ∧
      Tendsto I (nhdsWithin a₀ (Set.Ioi a₀)) atTop ∧
      Tendsto I atTop (𝓝 (A 0)) ∧
      (∀ T : ℕ → ℝ, (∀ r, 0 ≤ T r) →
        let ratio := fun r : ℕ => T r / timeScale d (r : ℝ)
        let p := fun r : ℕ => coverProb μ r (fun j => (j : ℝ) ≤ T r)
        (∀ α : ℝ, 0 < α → Tendsto ratio atTop (𝓝 α) →
          (α ≤ a₀ → ∀ M : ℝ, 0 < M → ∀ᶠ r : ℕ in atTop,
            ∀ y : Site d, p r y < Real.exp (-M * costScale d r)) ∧
          (a₀ < α → HasLogCost p (I α))) ∧
        (Tendsto ratio atTop atTop → HasLogCost p (A 0))) ∧
      HasLogCost (fun r => coverProb μ r (fun _ => True)) (A 0) ∧
      (∀ β : ℝ, 0 < β →
        (∀ u : ℝ, u = ρ β ↔
          0 < u ∧ a₀ * u ^ d < β ∧ u ^ (d - 2) * I (β / u ^ d) = A 0) ∧
        ρ β ≤ 1 ∧ (ρ β = 1 ↔ 5 ≤ d ∧ aStar ≤ β)) ∧
      ContinuousOn ρ (Set.Ioi 0) ∧
      StrictMonoOn ρ {β | 0 < β ∧ (d ≤ 4 ∨ β ≤ aStar)} ∧
      Tendsto ρ atTop (𝓝 1) ∧
      (∀ (ω : Steps d) (n w : ℕ), 1 ≤ n → (maxCentres ω n w).Nonempty) ∧
      (∀ᵐ ω ∂μ, ∀ w : ℕ → ℕ,
        let ratio := fun n : ℕ => (w n : ℝ) / timeScale d (b n)
        (∀ β : ℝ, 0 < β → Tendsto ratio atTop (𝓝 β) → WindowLimit ω b w (ρ β)) ∧
        (Tendsto ratio atTop atTop → WindowLimit ω b w 1)) := by sorry
