import Mathlib

namespace Prove2MeErdosPurdyTriangleShapes

abbrev Site (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def triangleCount {d : ℕ} (S : Finset (Site d)) (scales : Set ℝ)
    (a b c : ℝ) : ℕ := by
  classical
  exact ((S.powersetCard 3).filter fun T =>
    ¬ Collinear ℝ (T : Set (Site d)) ∧
      ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∃ t ∈ scales, dist x y = t * a ∧ dist y z = t * b ∧ dist z x = t * c).card

def classCounts (d n : ℕ) (scales : Set ℝ) (a b c : ℝ) : Set ℤ :=
  {v | 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧
    ∃ S : Finset (Site d), S.card = n ∧ (triangleCount S scales a b c : ℤ) = v}

def IsClassMaximum (d n : ℕ) (scales : Set ℝ) (v : ℤ) (equilateralAtTop : Prop) : Prop :=
  (∃ a b c : ℝ, v ∈ classCounts d n scales a b c) ∧
  ∀ a b c : ℝ, ∀ w ∈ classCounts d n scales a b c,
    w ≤ v ∧ (w = v → (a = c ↔ equilateralAtTop))

def orthogonalPairs (m : ℕ) : ℕ :=
  if 4 ∣ m then m else m - 1

def internalEquilaterals (m : ℕ) : ℕ :=
  4 * (m / 12) + (m % 12 - 8)

def rigidScore {r : ℕ} (n : ℕ) (u : Fin r → ℕ) : ℕ :=
  (∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, ∏ i ∈ T, u i) +
    ∑ i, orthogonalPairs (u i) * (n - u i)

def regularScore {r : ℕ} (n : ℕ) (u : Fin r → ℕ) : ℕ :=
  rigidScore n u + ∑ i, internalEquilaterals (u i)

def partitionScores (r n : ℕ) (score : (Fin r → ℕ) → ℕ) : Set ℤ :=
  {v | ∃ u : Fin r → ℕ, (∑ i, u i) = n ∧ (score u : ℤ) = v}

def exceptionalScore (k j : ℕ) (σ : ℤ) : ℤ :=
  let m : ℤ := 4 * (k : ℤ)
  let h : ℤ := σ * (j : ℤ)
  m ^ 3 + (6 + h) * m ^ 2 + 4 * h * m +
    (if j = 3 then 4 - 2 * σ else 0) - 16 * (Nat.minFac k : ℤ)

end Prove2MeErdosPurdyTriangleShapes
