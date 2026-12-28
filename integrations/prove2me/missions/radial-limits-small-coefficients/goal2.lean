import Definitions.Def_Prove2MeRadialPrescription

open Prove2MeRadialPrescription

open MeasureTheory Filter

theorem Prove2MeRadialPrescription.complex_data (ω M : ℝ → ℝ) (ho : Gauge ω) (hm : Majorant M)
    (g : ℝ → ℂ) (hg : Measurable g) :
    ∃ f : ℂ → ℂ, Controlled ω M f ∧
      ∀ᵐ t : ℝ ∂volume.restrict (Set.Ico 0 (2 * Real.pi)),
        Tendsto (fun r : ℝ => f (r * arc t)) (nhdsWithin 1 (Set.Iio 1)) (nhds (g t)) := by sorry
