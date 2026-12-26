import Mathlib

namespace Prove2MeErdosBalog

def IsAdmissible (P : Finset ℂ) : Prop :=
  ¬ Collinear ℝ (P : Set ℂ) ∧ ¬ EuclideanGeometry.Cospherical (P : Set ℂ)

def radii (P : Finset ℂ) : Set ℝ :=
  {r | 0 < r ∧ ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
    ¬ Collinear ℝ ({x, y, z} : Set ℂ) ∧
    ∃ c : ℂ, dist x c = r ∧ dist y c = r ∧ dist z c = r}

def minimumCount (m : ℕ) : ℕ :=
  (m + 1) / 2 - (if m % 3 = 0 ∨ m % 6 = 5 then 1 else 0)

def IsOptimalOrder (m N : ℕ) : Prop :=
  (N = m ∧ m % 6 ≠ 5) ∨
  (N = m + 1 ∧ (m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 5)) ∨
  (N = m + 2 ∧ (m % 6 = 1 ∨ m % 6 = 4))

def IsCenteredSelection (P : Finset ℂ) (N : ℕ) : Prop :=
  3 ≤ N ∧ ∃ c ∈ P, ∃ a : ℂ, a ≠ 0 ∧ ∀ z ∈ P, z ≠ c → (z - c) ^ N = a

end Prove2MeErdosBalog
