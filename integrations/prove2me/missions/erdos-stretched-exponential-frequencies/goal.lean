import Definitions.Def_Prove2MeErdosStretchedExponentialFrequencies

open Filter MeasureTheory Prove2MeErdosStretchedExponentialFrequencies
open scoped Topology

theorem Prove2MeErdosStretchedExponentialFrequencies.gaussian_limit
    (c α A C : ℝ) (hc : 1 < c) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (m : ℕ → ℤ) (hm : ∀ k : ℕ, 1 ≤ k →
      |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A)
    (θ : ℕ → ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hsub : B ⊆ Set.Ico (0 : ℝ) 1) (hpos : 0 < volume B) (t : ℝ) :
    Tendsto (fun N : ℕ =>
      (volume {x : ℝ | x ∈ B ∧ normalizedSum m θ N x ≤ t}).toReal / (volume B).toReal)
      atTop (𝓝 (standardNormalCDF t)) := by sorry
