import Definitions.Def_Prove2MeRegularLevelCurve

open Prove2MeRegularLevelCurve

open MeasureTheory Filter

theorem Prove2MeRegularLevelCurve.regular_level : ∃ (f : ℂ → ℂ) (c : ℝ) (γ : ℝ → ℂ) (p : ℂ),
    DifferentiableOn ℂ f disc ∧ (∃ B : ℝ, ∀ z ∈ disc, ‖f z‖ ≤ B) ∧ 0 < c ∧
    (∀ z ∈ level f c, deriv f z ≠ 0) ∧ γ 0 ∈ level f c ∧
    Set.range γ = connectedComponentIn (level f c) (γ 0) ∧
    Function.Injective γ ∧ (∀ t, AnalyticAt ℝ γ t) ∧ InfiniteLength γ ∧
    ‖p‖ = 1 ∧ Tendsto γ atBot (nhds p) ∧ Tendsto γ atTop (nhds p) := by sorry
