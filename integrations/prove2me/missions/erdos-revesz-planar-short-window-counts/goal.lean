import Definitions.Def_Prove2MeErdosReveszPlanarFreshCounts

open Filter MeasureTheory Prove2MeErdosReveszPlanarFreshCounts
open scoped Topology

theorem Prove2MeErdosReveszPlanarFreshCounts.short_window_count_law
    (n m : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hshort : Tendsto (fun k => logLength (m k) / logLength (n k)) atTop (𝓝 0)) :
    let H := fun k => logLength (n k)
    let L := fun k => logLength (m k)
    let A := fun k => (L k) ^ 2 / H k
    let F := fun k ω => (freshCount (n k) (m k) ω : ℝ)
    let R := fun k ω => (windowRange (n k) (m k) ω : ℝ)
    let U := fun k ω => F k ω / R k ω
    let D := fun k ω => Real.log (R k ω / max (F k ω) 1)
    let V := fun k ω => Real.pi * (endpointVisits (n k) ω : ℝ)
    let E := fun k ω => V k ω / H k
    (∀ x : ℝ, 0 ≤ x →
      Tendsto (fun k => walkProb {ω | x < E k ω}) atTop (𝓝 (Real.exp (-x)))) ∧
    VanishesInProbability (fun k ω =>
      logCount (n k) (m k) ω / L k - max 0 (1 - H k * E k ω / (L k) ^ 2)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => walkProb {ω | ∃ u ∈ Set.Icc a b,
        ε < |logCount (n k) (criticalLength (n k) u) ω / Real.sqrt (H k) -
          max 0 (u - E k ω / u)|}) atTop (𝓝 0)) ∧
    (∀ u : ℝ, 0 < u → ∀ x : ℝ, 0 < x →
      Tendsto (fun k => walkProb {ω |
        logCount (n k) (criticalLength (n k) u) ω / logLength (criticalLength (n k) u) ≤ x})
        atTop (𝓝 (Real.exp (-(u ^ 2 * max 0 (1 - x)))))) ∧
    (∀ t₀ : ℝ, 0 < t₀ → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, t₀ ≤ t →
      |walkProb {ω | Real.exp (-t) ≤ U k ω} /
        (1 - Real.exp (-(min t (L k) * L k / H k))) - 1| < ε) ∧
    Tendsto (fun k => walkProb {ω | 0 < F k ω} / (1 - Real.exp (-(A k))))
      atTop (𝓝 1) ∧
    (∀ p : ℝ, 0 < p →
      Tendsto (fun k => (∫ ω, (U k ω) ^ p ∂walkLaw) / (L k / (p * H k)))
        atTop (𝓝 1) ∧
      Tendsto (fun k => (∫ ω, (F k ω) ^ p ∂walkLaw) /
        ((Real.pi * (m k : ℝ) / L k) ^ p * (L k / (p * H k)))) atTop (𝓝 1)) ∧
    (Tendsto A atTop (𝓝 0) →
      Tendsto (fun k => walkProb {ω | F k ω = 0}) atTop (𝓝 1) ∧
      ∀ x : ℝ, Tendsto (fun k =>
        walkProb {ω | 0 < F k ω ∧ Real.log (F k ω) / L k ≤ x} /
          walkProb {ω | 0 < F k ω}) atTop (𝓝 (max 0 (min x 1)))) ∧
    (∀ a : ℝ, 0 < a → Tendsto A atTop (𝓝 a) →
      Tendsto (fun k => walkProb {ω | ¬ (F k ω = 0 ↔ a < E k ω)}) atTop (𝓝 0)) ∧
    (Tendsto A atTop atTop →
      Tendsto (fun k => walkProb {ω | 0 < F k ω}) atTop (𝓝 1) ∧
      VanishesInProbability (fun k ω => L k / H k * D k ω - E k ω) ∧
      ∀ f : ℝ × ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
        Tendsto (fun k => ∫ ω, f (E k ω,
          Real.sqrt (L k / H k) * (D k ω - V k ω / L k)) ∂walkLaw)
          atTop (𝓝 (mixedNormalMean f))) := by sorry
