import Mathlib

namespace Prove2MeMixedLurothInterval

noncomputable def lurothValue (d : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹

def digitSet (admissible : ℕ → Prop) : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ i, 2 ≤ d i ∧ admissible (d i)) ∧ x = lurothValue d}

def upperDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => d ≤ k)

def lowerDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => k ≤ d)

def setSum (A B : Set ℝ) : Set ℝ :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = x + y}

end Prove2MeMixedLurothInterval
