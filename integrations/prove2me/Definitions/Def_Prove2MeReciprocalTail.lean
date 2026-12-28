import Mathlib

namespace Prove2MeReciprocalTail

noncomputable section

def Mass (d N : ℕ) : Set ℝ :=
  {x | ∃ Y : Finset ℕ, (∀ y ∈ Y, 0 < y ∧ N ≤ y) ∧
    (∀ y ∈ Y, ∀ F : Finset ℕ, F ⊆ Y → (∀ t ∈ F, t < y) →
      ∀ r : ℕ, r < d → (∑ t ∈ F, t) + r ≠ y) ∧
    x = ∑ y ∈ Y, (1 : ℝ) / y}

def price (d k : ℕ) : ℝ := Real.log ((k : ℝ)+1) / ((d : ℝ)-1+k)

def firstCoeff (d k : ℕ) : ℝ :=
  (k : ℝ)/2 + (k : ℝ)/(2*(k+1 : ℝ)) +
    ((d : ℝ)-1) / (((d : ℝ)-1+k)*(k+1 : ℝ))

def correction (d k : ℕ) : ℝ :=
  let m := (k+1)/2
  let c := (k : ℝ) * ((k : ℝ)+2) / (2*((d : ℝ)-1+k))
  Real.log (c*m/((k : ℝ)+1)) + Real.eulerMascheroniConstant - 1 -
    ((k : ℝ)+1)/k * ((∑ j ∈ Finset.Icc 1 m, (1 : ℝ)/j) - 1)

end

end Prove2MeReciprocalTail
