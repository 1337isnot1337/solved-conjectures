import Mathlib

open scoped Classical

namespace Prove2MeErdosHerzogPiranianUnivalentSeries

noncomputable def shell (E : Set ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ j : ℕ) (2 ^ (j + 1))).filter (fun n => n ∈ E)

noncomputable def occupiedCount (E : Set ℕ) (J : ℕ) : ℕ :=
  ((Finset.range J).filter (fun j => (shell E j).Nonempty)).card

noncomputable def upperShellDensity (E : Set ℕ) : ℝ :=
  Filter.limsup (fun j : ℕ => (occupiedCount E (j + 1) : ℝ) / ((j : ℝ) + 1)) Filter.atTop

noncomputable def deficit (E : Set ℕ) (J : ℕ) : ℕ :=
  (Finset.range (J + 1)).sup (fun i => J - i - 16 * (occupiedCount E J - occupiedCount E i))

noncomputable def shellMass (E : Set ℕ) (j : ℕ) : ℝ :=
  ∑ n ∈ shell E j, (n : ℝ)⁻¹

def DivergentReciprocals (E : Set ℕ) : Prop :=
  ¬ Summable (fun n : E => (n.val : ℝ)⁻¹)

def GapsTendToInfinity (E : Set ℕ) : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ m ∈ E, ∀ n ∈ E, N ≤ m → m < n → B ≤ n - m

end Prove2MeErdosHerzogPiranianUnivalentSeries
