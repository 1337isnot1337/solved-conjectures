import Definitions.Def_Prove2MeTernaryRealization

open Prove2MeTernaryRealization

theorem Prove2MeTernaryRealization.realization_iff (n : ℕ) (A : Set (Vec n)) (hA : 0 ∉ A) :
    realizable A ↔ ¬ separableByQuadratic A := by sorry
