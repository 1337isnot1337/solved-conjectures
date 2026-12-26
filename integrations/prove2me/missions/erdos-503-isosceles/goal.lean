import Mathlib

theorem Prove2MeErdos503.isosceles_maximum
    (d : ℕ) (hd : d = 26 ∨ d = 34 ∨ d = 42) :
    IsGreatest
      {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧
        ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
          dist x y = dist x z ∨ dist x y = dist y z ∨ dist x z = dist y z}
      (d * (d + 1) / 2 + 1) := by sorry
