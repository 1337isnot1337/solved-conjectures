import Mathlib

namespace Prove2MeCheckerboardColdSpots

abbrev Coordinates (n : ℕ) := Fin n → ℝ

def checkerboard (n : ℕ) : Set (Coordinates n) :=
  {x | ∃ m : Fin n → ℤ, Even (∑ i, m i) ∧ ∀ i, x i = m i}

def dualCheckerboard (n : ℕ) : Set (Coordinates n) :=
  {x | ∃ (m : Fin n → ℤ) (b : ℝ), (b = 0 ∨ b = 1 / 2) ∧ ∀ i, x i = m i + b}

noncomputable def distanceSquared {n : ℕ} (x y : Coordinates n) : ℝ :=
  ∑ i, (x i - y i)^2

noncomputable def gaussianSum {n : ℕ} (L : Set (Coordinates n)) (a : ℝ)
    (z : Coordinates n) : ℝ :=
  ∑' x : L, Real.exp (-a * distanceSquared x.val z)

noncomputable def distanceToLatticeSquared {n : ℕ} (L : Set (Coordinates n))
    (z : Coordinates n) : ℝ :=
  sInf (Set.range (fun x : L => distanceSquared x.val z))

def ColdSpot {n : ℕ} (L : Set (Coordinates n)) (a : ℝ) (z : Coordinates n) : Prop :=
  ∀ x, gaussianSum L a z ≤ gaussianSum L a x

def DeepHole {n : ℕ} (L : Set (Coordinates n)) (z : Coordinates n) : Prop :=
  ∀ x, distanceToLatticeSquared L x ≤ distanceToLatticeSquared L z

end Prove2MeCheckerboardColdSpots
