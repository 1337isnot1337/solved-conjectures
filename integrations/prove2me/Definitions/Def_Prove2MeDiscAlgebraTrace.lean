import Mathlib

namespace Prove2MeDiscAlgebraTrace

open MeasureTheory Filter

noncomputable section

def disc : Set ℂ := {z | ‖z‖ < 1}

def arc (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

def circle : Set ℂ := {z | ‖z‖ = 1}

def Reparametrized (g : ℂ → ℂ) : Prop :=
  ∃ (f : ℂ → ℂ) (φ : ℝ → ℝ), ContinuousOn f {z | ‖z‖ ≤ 1} ∧
    DifferentiableOn ℂ f disc ∧ Continuous φ ∧ StrictMono φ ∧
    (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, g (arc t) = f (arc (φ t))

def shapiro (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((2 : ℂ)^(n+1))⁻¹ * (star z)^(2^(n+1) : ℕ)

end

end Prove2MeDiscAlgebraTrace
