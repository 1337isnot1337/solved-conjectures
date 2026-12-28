import Mathlib

namespace Prove2MeRadialPrescription

open MeasureTheory Filter

noncomputable section

def disc : Set ℂ := {z | ‖z‖ < 1}

def arc (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

def Gauge (ω : ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → 0 < ω t) ∧ MonotoneOn ω (Set.Ioi 0) ∧
    Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

def Majorant (M : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < M t) ∧ MonotoneOn M (Set.Ico 0 1) ∧
    ∀ A : ℝ, ∃ t ∈ Set.Ico (0 : ℝ) 1, A < M t

def Controlled (ω M : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f disc ∧ (∀ z ∈ disc, ‖f z‖ ≤ M ‖z‖) ∧
    ∃ a : ℕ → ℂ, (∀ z ∈ disc, HasSum (fun n => a n * z^n) (f z)) ∧
      Summable (fun n => ‖a n‖^2 * ω ‖a n‖)

end

end Prove2MeRadialPrescription
