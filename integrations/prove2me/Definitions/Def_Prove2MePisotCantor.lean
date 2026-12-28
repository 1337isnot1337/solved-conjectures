import Mathlib

namespace Prove2MePisotCantor

open Filter
open scoped Classical

noncomputable section

def CubicPisot (a : ℝ) : Prop :=
  1 < a ∧ IsIntegral ℤ a ∧ (minpoly ℚ a).natDegree = 3 ∧
  ∀ z : ℂ, (minpoly ℚ a).eval₂ (algebraMap ℚ ℂ) z = 0 → z ≠ (a : ℂ) → ‖z‖ < 1

def TwoDigit (a x : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ i, e i = 0 ∨ e i = 1) ∧
    x = (a-1) * ∑' i : ℕ, e i / a^(i+1)

def UniformPowers (a x : ℝ) : Prop :=
  ∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i =>
      Int.fract (x * a^(i+1)) ∈ Set.Ico l u).card : ℝ) / n) atTop (nhds (u-l))

end

end Prove2MePisotCantor
