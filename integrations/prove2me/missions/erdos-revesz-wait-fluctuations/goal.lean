import Definitions.Def_Prove2MeErdosReveszWaitFluctuations

open Filter MeasureTheory Prove2MeErdosReveszNewSite
open scoped Classical Topology

theorem Prove2MeErdosReveszNewSite.gumbel_and_starvation_limits
    (d : ℕ) (hd : 3 ≤ d) :
    let μ := walkLaw d hd
    let q := containment μ
    let rate := fun s : ℕ => q s - q (s + 1)
    let α := ((d : ℝ) - 2) / (d : ℝ)
    let c := ((d : ℝ) - 2) * (volume (Metric.ball (0 : Space d) 1)).toReal / 2
    ∃ g lam I : ℝ, ∃ R : ℕ → ℝ, ∃ k : ℝ → ℕ,
      let u := fun s => (R s) ^ 2 / (α * I)
      let B := fun n => Real.rpow ((d : ℝ) - 2) (2 / ((d : ℝ) - 2)) *
        Real.rpow I (-1 / α) * waitScale d n
      let T := fun s (ω : Steps d) => rate s * (lifetime ω s : ℝ)
      let N := fun s (ω : Steps d) => g * rate s *
        (((Finset.Icc 0 (lifetime ω s)).image (position ω)).card : ℝ)
      let Y := fun s (ω : Steps d) =>
        (T s ω, Real.sqrt (rate s) • asVector (position ω (lifetime ω s)))
      0 < g ∧ HasSum (fun j : ℕ => (μ {ω | position ω j = 0}).toReal) g ∧
      0 < lam ∧ IsGLB (ballEnergies d) lam ∧
      0 < I ∧ IsLeast ((fun r : ℝ => 2 * g * c * r ^ (d - 2) + lam / r ^ 2) '' Set.Ioi 0) I ∧
      (∀ s : ℕ, 0 < s → 0 < rate s ∧ 1 < R s ∧ (R s) ^ d * Real.log (R s) = (s : ℝ)) ∧
      (∀ v : ℝ, 0 < v → IsLeast {s : ℕ | 0 < s ∧ v * rate s ≤ 1} (k v)) ∧
      Tendsto (fun s => rate s * u s / q s) atTop (𝓝 1) ∧
      (∀ (x : ℝ) (t : ℕ → ℕ),
        Tendsto (fun s => ((t s : ℝ) - (s : ℝ)) / u s) atTop (𝓝 x) →
        Tendsto (fun s => q (t s) / q s) atTop (𝓝 (Real.exp (-x))) ∧
        Tendsto (fun s => rate (t s) / rate s) atTop (𝓝 (Real.exp (-x)))) ∧
      (∀ᵐ ω ∂μ,
        (∀ a : ℕ, a ≤ 1 → IsWaitSequence ω a (waitAt ω a)) ∧
        ∀ s : ℕ, 0 < s → ∃ j : ℕ, s < waitAt ω 0 j) ∧
      (∀ a : ℕ, a ≤ 1 →
        GumbelLimits μ (fun n ω => (runningMax a (waitAt ω a) n : ℝ))
          (fun n => k (n : ℝ)) u B α ∧
        GumbelLimits μ (fun n ω => (gapMax ω a n : ℝ))
          (fun n => k (g * (n : ℝ))) u B α) ∧
      ExponentialLimits μ T ∧ ExponentialLimits μ N ∧
      (∀ s : ℕ, 0 < s → Measurable (Y s)) ∧
      (∀ f : ℝ × Space d → ℝ, Continuous f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
        Tendsto (fun s => ∫ ω, f (Y s ω) ∂μ) atTop (𝓝 (mixedMean d f))) ∧
      MomentLimits μ (fun s ω => ‖(Y s ω).2‖) (fun p => mixedMean d (fun y => ‖y.2‖ ^ p)) := by sorry
