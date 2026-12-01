import Mathlib

namespace Prove2MeLurothDiameterThreshold

noncomputable def lurothValue (d : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹

def digitSet (admissible : ℕ → Prop) : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ i, 2 ≤ d i ∧ admissible (d i)) ∧ x = lurothValue d}

def upperDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => d ≤ k)

def lowerDigitSet (k : ℕ) : Set ℝ := digitSet (fun d => k ≤ d)

def setSum (A B : Set ℝ) : Set ℝ :=
  {z | ∃ x ∈ A, ∃ y ∈ B, z = x + y}

noncomputable def diameter (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) - 1)

noncomputable def totalDiameter {n : ℕ} (k : Fin n → ℕ) : ℝ :=
  ∑ i, diameter (k i)

def familySum {n : ℕ} (k : Fin n → ℕ) : Set ℝ :=
  {z | ∃ x : Fin n → ℝ, (∀ i, x i ∈ lowerDigitSet (k i)) ∧ z = ∑ i, x i}

def CoversResidues (S : Set ℝ) : Prop :=
  ∀ x : ℝ, ∃ y ∈ S, ∃ m : ℤ, y = x + m

end Prove2MeLurothDiameterThreshold
