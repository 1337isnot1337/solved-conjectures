import Definitions.Def_Prove2MeMalek

open Prove2MeMalek

open scoped BigOperators

theorem Prove2MeMalek.negative_transform {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DoublyStochastic A) (k : ℕ) (hk : k ≤ n) :
    subpermanents (negativeTransform A) k ≤ subpermanents A k := by sorry
