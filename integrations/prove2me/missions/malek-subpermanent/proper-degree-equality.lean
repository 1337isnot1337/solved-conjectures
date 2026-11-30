import Definitions.Def_Prove2MeMalek

open Prove2MeMalek

open scoped BigOperators

theorem Prove2MeMalek.proper_degree_equality {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : DoublyStochastic A)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    subpermanents (negativeTransform A) k = subpermanents A k ↔
      (∀ i j, A i j = 1 / (n : ℝ)) := by sorry
