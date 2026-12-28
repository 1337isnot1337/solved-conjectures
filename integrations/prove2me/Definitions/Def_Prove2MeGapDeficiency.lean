import Mathlib

namespace Prove2MeGapDeficiency

open MeasureTheory Filter

noncomputable section

def disc : Set ℂ := {z | ‖z‖ < 1}

def arc (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

def Gaps (q : ℝ) (n : ℕ → ℕ) : Prop :=
  1 ≤ n 0 ∧ ∀ k, q * (n k : ℝ) ≤ n (k+1)

def Expansion (f : ℂ → ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ) : Prop :=
  ∀ z ∈ disc, HasSum (fun k => a k * z^(n k)) (f z)

def growth (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * Real.pi, Real.log (max 1 ‖f (r * arc t)‖)) / (2 * Real.pi)

def proximity (f : ℂ → ℂ) (r : ℝ) (w : ℂ) (δ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * Real.pi,
    Real.log (max 1 (max δ ‖f (r * arc t) - w‖)⁻¹)) / (2 * Real.pi)

end

end Prove2MeGapDeficiency
