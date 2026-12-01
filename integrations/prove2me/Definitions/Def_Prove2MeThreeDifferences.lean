import Mathlib

namespace Prove2MeThreeDifferences

def Avoids (d : Fin 3 → ℕ) (A : Set ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ i : Fin 3, y-x ≠ (d i : ℤ)

noncomputable def prefixCount (A : Set ℤ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun k => (k : ℤ) ∈ A)).card

noncomputable def upperDensity (A : Set ℤ) : ℝ :=
  Filter.limsup (fun n : ℕ => (prefixCount A n : ℝ) / n) Filter.atTop

noncomputable def packingDensity (d : Fin 3 → ℕ) : ℝ :=
  sSup {ρ : ℝ | ∃ A : Set ℤ, Avoids d A ∧ upperDensity A = ρ}

noncomputable def distToInteger (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

noncomputable def circleValue (d : Fin 3 → ℕ) : ℝ :=
  sSup ((fun t : ℝ => (Finset.univ : Finset (Fin 3)).inf' Finset.univ_nonempty
    (fun i => distToInteger ((d i : ℝ)*t))) '' Set.Icc 0 1)

end Prove2MeThreeDifferences
