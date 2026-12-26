import Mathlib

namespace Prove2MeErdosPurdyIsosceles

abbrev Site (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def triangleCount {d : ℕ} (S : Finset (Site d)) : ℕ := by
  classical
  exact ((S.powersetCard 3).filter fun T =>
    ¬ Collinear ℝ (T : Set (Site d)) ∧
      ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist x y = dist x z).card

def IsExactMaximum (d n : ℕ) (v : ℤ) : Prop :=
  (∀ S : Finset (Site d), S.card = n → (triangleCount S : ℤ) ≤ v) ∧
  ∃ S : Finset (Site d), S.card = n ∧ (triangleCount S : ℤ) = v

def circleTerm (c : ℕ) : ℤ :=
  (c : ℤ) * (((c : ℤ) - 1) / 2) -
    (if c % 6 = 3 then 2 * (c : ℤ) / 3 else 0)

def spatialScore (c m : ℕ) : ℤ :=
  (m : ℤ) * (Nat.choose c 2 : ℤ) +
    (c : ℤ) * ((m : ℤ) + (m : ℤ) / 2) + circleTerm c

def circleLoss (c : ℕ) : ℤ :=
  (Nat.choose c 3 : ℤ) - circleTerm c

def evenLoss {p : ℕ} (c : Fin p → ℕ) : ℤ :=
  ∑ i, (circleLoss (c i) + (if c i % 6 = 2 then 1 else 0))

def oddLoss {p : ℕ} (c : Fin p → ℕ) (m : ℕ) : ℤ :=
  (∑ i, circleLoss (c i)) + (Nat.choose m 3 : ℤ) +
    (∑ i, (c i : ℤ)) * ((Nat.choose m 2 : ℤ) - (m : ℤ) - (m : ℤ) / 2)

end Prove2MeErdosPurdyIsosceles
