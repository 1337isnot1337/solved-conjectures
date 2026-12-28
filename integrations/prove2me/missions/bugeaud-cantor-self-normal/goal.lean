import Definitions.Def_Prove2MeSelfNormalCantor

open Prove2MeSelfNormalCantor

open MeasureTheory

theorem Prove2MeSelfNormalCantor.almost_every_base : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
    Generic (1 + cantorSample u) := by sorry
