import Definitions.Def_Prove2MeThreeDifferences

open Prove2MeThreeDifferences

open scoped BigOperators

theorem Prove2MeThreeDifferences.exact_density (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i) (hdist : Function.Injective d) :
    packingDensity d = circleValue d ∧
    ∃ (i j : Fin 3) (_ : i ≠ j) (A : Set ℤ),
      Avoids d A ∧
      (∀ x : ℤ, x ∈ A ↔ x + (d i : ℤ) + (d j : ℤ) ∈ A) ∧
      upperDensity A = packingDensity d := by sorry
