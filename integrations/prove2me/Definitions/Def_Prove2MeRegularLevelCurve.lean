import Mathlib

namespace Prove2MeRegularLevelCurve

open MeasureTheory Filter

noncomputable section

def disc : Set ℂ := {z | ‖z‖ < 1}

def level (f : ℂ → ℂ) (c : ℝ) : Set ℂ := {z | z ∈ disc ∧ ‖f z‖ = c}

def InfiniteLength (γ : ℝ → ℂ) : Prop :=
  ∀ R : ℝ, ∃ (m : ℕ) (t : ℕ → ℝ), StrictMono t ∧
    R < ∑ i ∈ Finset.range m, dist (γ (t i)) (γ (t (i+1)))

end

end Prove2MeRegularLevelCurve
