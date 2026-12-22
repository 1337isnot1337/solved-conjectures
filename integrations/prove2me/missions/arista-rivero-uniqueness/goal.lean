import Definitions.Def_Prove2MeRenewalUniqueness

open Filter MeasureTheory
open scoped ENNReal Topology

open Prove2MeRenewalUniqueness

theorem Prove2MeRenewalUniqueness.density_unique {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ → Ω → ℝ) (hX : levy μ X)
    (q : ℝ) (hq : 0 ≤ q) (hd : q = 0 → ∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot)
    (f g : ℝ → ℝ≥0∞) (hf : solution μ X q f) (hg : solution μ X q g) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), f t = g t := by sorry
