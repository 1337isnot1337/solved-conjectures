import Definitions.Def_Prove2MeDiscAlgebraTrace

open Prove2MeDiscAlgebraTrace

open MeasureTheory Filter

theorem Prove2MeDiscAlgebraTrace.large_closed_agreement (h : ℂ → ℂ) (hc : ContinuousOn h circle) (ε : ℝ) (he : 0 < ε) :
    ∃ (g : ℂ → ℂ) (E : Set ℂ), Reparametrized g ∧
      (∀ z ∈ circle, ‖g z‖ ≤ sSup ((fun w => ‖h w‖) '' circle)) ∧
      IsClosed E ∧ E ⊆ circle ∧ Set.EqOn g h E ∧
      ENNReal.ofReal (2 * Real.pi - ε) < volume {t : ℝ | t ∈ Set.Ico 0 (2 * Real.pi) ∧ arc t ∈ E} := by sorry
