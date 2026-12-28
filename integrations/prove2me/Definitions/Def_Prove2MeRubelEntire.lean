import Mathlib

namespace Prove2MeRubelEntire

open MeasureTheory Filter

noncomputable section

def exceptional : Set ℂ :=
  {z | |z.im| ≤ -z.re ∨ ∃ n : ℕ, 1 ≤ n ∧
    ‖z - (4 : ℂ)^n‖ ≤ Real.exp (-((4 : ℝ)^(n^2)))}

def TranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z

def BoundedOnSet (f : ℂ → ℂ) : Prop := ∃ B : ℝ, ∀ z ∈ exceptional, ‖f z‖ ≤ B

def AwayOffSet (f : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z ∉ exceptional → c ≤ ‖f z‖

end

end Prove2MeRubelEntire
