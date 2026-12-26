import Definitions.Def_Prove2MeErdosReveszPartialCubeProfiles

open Filter MeasureTheory Prove2MeErdosReveszPartialCubeProfiles
open scoped Topology

theorem Prove2MeErdosReveszPartialCubeProfiles.moving_cube_limits
    (d : ℕ) (hd : 3 ≤ d) :
    let μ := walkLaw d hd
    ∃ (g : ℝ) (ρ : ℝ → WithTop ℝ → ℝ) (H : ℝ → WithTop ℝ → Space d → ℝ),
      0 < g ∧ HasSum (fun k : ℕ => (μ {ω | position ω k = 0}).toReal) g ∧
      (∀ p : ℝ, 0 < p → p < 1 →
        (∀ b : WithTop ℝ, 0 < b → Optimum g p b (ρ p b) (H p b) ∧ ρ p b ≤ ρ p ⊤) ∧
        ((∃ t : ℝ, 0 < t ∧ ρ p (t : WithTop ℝ) = ρ p ⊤) ↔ 5 ≤ d)) ∧
      (∀ᵐ ω ∂μ, ∀ p : ℝ, 0 < p → p < 1 → ∀ b : WithTop ℝ, 0 < b →
        let D := radius ω p b
        let near := NearLimit ω p b (ρ p b)
        Tendsto (fun n : ℕ => (D n : ℝ) / scale d n) atTop (𝓝 (ρ p b)) ∧
        Tendsto (fun n : ℕ => (2 * (D n : ℝ) + 1) ^ d / scale d n ^ d)
          atTop (𝓝 ((2 * ρ p b) ^ d)) ∧
        near (fun n z _ _ => Real.log (1 + ‖asVector z‖) / Real.log (n : ℝ)) (1 / 2) ∧
        ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
          near (occupation ω φ) (∫ x : Space d, φ x * (H p b x) ^ 2) ∧
          near (traceStat ω φ) (∫ x : Space d, φ x * traceDensity g (H p b) x)) := by sorry
