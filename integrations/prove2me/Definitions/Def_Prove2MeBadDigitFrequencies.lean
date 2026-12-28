import Mathlib

namespace Prove2MeBadDigitFrequencies

open Filter
open scoped Classical

noncomputable section

def Bad (c x : ℝ) : Prop :=
  ∀ (q : ℕ), 1 ≤ q → ∀ a : ℤ, c ≤ (q : ℝ) * |(q : ℝ) * x - a|

def digit (b : ℕ) (x : ℝ) (i : ℕ) : ℕ :=
  ⌊(b : ℝ) * Int.fract ((b : ℝ)^i * x)⌋₊

def Frequencies (b : ℕ) (p : Fin b → ℝ) (x : ℝ) : Prop :=
  ∀ i : Fin b, Tendsto
    (fun n : ℕ => (((Finset.range n).filter fun j => digit b x j = i.val).card : ℝ) / n)
    atTop (nhds (p i))

end

end Prove2MeBadDigitFrequencies
