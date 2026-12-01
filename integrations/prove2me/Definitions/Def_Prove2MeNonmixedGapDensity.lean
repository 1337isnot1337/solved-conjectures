import Mathlib

namespace Prove2MeNonmixedGapDensity

noncomputable def prefixDensity (A : Set ℤ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter (fun a => (a : ℤ) ∈ A)).card : ℝ) / N

noncomputable def upperDensity (A : Set ℤ) : ℝ := Filter.limsup (prefixDensity A) Filter.atTop

noncomputable def lowerDensity (A : Set ℤ) : ℝ := Filter.liminf (prefixDensity A) Filter.atTop

def differences (a b k m : ℕ) : Set ℤ :=
  {x | ∃ i j : ℕ, i ≤ k ∧ j ≤ m ∧ 0 < i+j ∧ x = (i*a+j*b : ℕ)}

def Avoids (D A : Set ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y-x ∉ D

noncomputable def packingDensity (D : Set ℤ) : ℝ :=
  sSup {s : ℝ | ∃ A : Set ℤ, Avoids D A ∧ s = upperDensity A}

noncomputable def distanceToInteger (x : ℝ) : ℝ :=
  let frac := x - (Int.floor x : ℝ)
  min frac (1-frac)

noncomputable def circleDensity (D : Set ℤ) : ℝ :=
  sSup ((fun t : ℝ => sInf ((fun d : ℤ => distanceToInteger ((d : ℝ)*t)) '' D)) ''
    Set.Icc (0 : ℝ) 1)

noncomputable def predicted (a b k m : ℕ) : ℝ :=
  let s := (k+m+1 : ℤ)
  let d := ((a : ℤ) - b) / s
  let r := ((a : ℤ) - b) % s
  if r = 0 then 1 / (s : ℝ)
  else if r ≤ (m : ℤ) then
    ((b : ℝ) + (k : ℝ)*d) / ((k : ℝ)*a + ((m : ℝ)+1)*b)
  else ((a : ℝ)-(m : ℝ)*((d : ℝ)+1)) / (((k : ℝ)+1)*a+(m : ℝ)*b)

end Prove2MeNonmixedGapDensity
