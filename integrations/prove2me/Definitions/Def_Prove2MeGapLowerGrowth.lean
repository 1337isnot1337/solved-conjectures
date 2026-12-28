import Mathlib

namespace Prove2MeGapLowerGrowth

open MeasureTheory Filter

noncomputable section

def disc : Set ℂ := {z | ‖z‖ < 1}

def arc (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

def Gaps (q : ℝ) (n : ℕ → ℕ) : Prop :=
  1 ≤ n 0 ∧ ∀ k, q * (n k : ℝ) ≤ n (k+1)

def Expansion (f : ℂ → ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ) : Prop :=
  ∀ z ∈ disc, HasSum (fun k => a k * z^(n k)) (f z)

def largest (a : ℕ → ℂ) (n : ℕ → ℕ) (r : ℝ) : ℝ :=
  sSup (Set.range fun k => ‖a k‖ * r^(n k))

end

end Prove2MeGapLowerGrowth
