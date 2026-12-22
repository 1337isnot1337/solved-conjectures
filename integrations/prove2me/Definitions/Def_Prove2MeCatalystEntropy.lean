import Mathlib

open MeasureTheory

namespace Prove2MeCatalystEntropy

def finiteProb (x : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ HasSum x 1 ∧ Summable (fun i => Real.negMulLog (x i))

noncomputable def entropyOf (x : ℕ → ℝ) : ℝ := ∑' i, Real.negMulLog (x i)

noncomputable def massAbove (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' i, if Real.exp (-t) ≤ x i then x i else 0

noncomputable def excess (x c : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑' ij : ℕ × ℕ, max (x ij.1 * c ij.2 - p) 0

end Prove2MeCatalystEntropy
