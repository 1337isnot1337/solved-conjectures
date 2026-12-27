import Definitions.Def_Prove2MeErdosReveszCubeCentres

open Filter MeasureTheory Prove2MeErdosReveszCubeCentres
open scoped Topology

theorem Prove2MeErdosReveszCubeCentres.joint_entry_and_uniform_centre_limit
    (d : ℕ) (hd : 3 ≤ d) :
    (∀ (ω : Steps d) (n : ℕ), 1 ≤ n →
      (maxCentres ω n).Nonempty ∧
      ∀ z ∈ maxCentres ω n, entryTime ω n z ∈ Finset.Icc 1 n) ∧
    (∀ f : ℝ × Space d → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      let g := fun p : ℝ × Space d => f (p.1, Real.sqrt (p.1 / (d : ℝ)) • p.2)
      (∀ n : ℕ, 1 ≤ n → Integrable (tieAverage n f) (walkLaw d hd)) ∧
      Integrable g (uniformGaussian d) ∧
      Tendsto (fun n : ℕ => ∫ ω, tieAverage n f ω ∂(walkLaw d hd))
        atTop (𝓝 (∫ p, g p ∂(uniformGaussian d)))) := by sorry
