import Definitions.Def_Prove2MeQuantumThree

open Prove2MeQuantumThree

theorem Prove2MeQuantumThree.sharp_factor :
    (∀ A : Fin 3 → Mat, balanced A → (7/4 : ℝ) * productDet A ≤ lhsValue A) ∧
    ∀ c : ℝ, 7/4 < c → ∃ A : Fin 3 → Mat, balanced A ∧
      0 < productDet A ∧ lhsValue A < c * productDet A := by sorry
