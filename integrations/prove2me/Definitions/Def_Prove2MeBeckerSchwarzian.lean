import Mathlib

namespace Prove2MeBeckerSchwarzian

open MeasureTheory Filter

noncomputable section

def exterior : Set ℂ := {z | 1 < ‖z‖}

def Normalized (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f exterior ∧ Set.InjOn f exterior ∧
    ∃ c : ℂ, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ‖f z - z - c‖ < ε

def pre (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (deriv f) z / deriv f z

def schwarz (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (pre f) z - (pre f z)^2 / 2

def stripMap (z : ℂ) : ℂ := Complex.log ((z+1)/(z-1))

def limitMap (z : ℂ) : ℂ := 2 / stripMap z

def approximant (n : ℕ) (z : ℂ) : ℂ :=
  let b : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let α := b / (n + b)
  2 * α / (Complex.exp (α * stripMap z) - 1)

end

end Prove2MeBeckerSchwarzian
