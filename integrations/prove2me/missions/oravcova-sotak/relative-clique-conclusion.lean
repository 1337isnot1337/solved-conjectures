import Definitions.Def_Prove2MeOravcovaSotakConditional

open Prove2MeOravcovaSotakConditional

open scoped BigOperators

theorem Prove2MeOravcovaSotakConditional.relative_clique_conclusion (_h5 : R5) (_h6 : R6) (_h7 : R7) (_h8 : R8)
    (k : ℕ) (_hk : k ∈ [5,6,7,8]) (D : List ℕ) (_hD : Primitive k D)
    (_hχ : (graph D).chromaticNumber = (k : ℕ∞)+1) :
    D.Perm [1,4,5,6,7] ∨
      (∃ m : ℕ, 0 < m ∧ D.Perm (4*m :: (2*m+1) :: List.range' 1 (2*m-1))) ∨
        ∃ S : Finset ℤ, (graph D).IsNClique k S := by sorry
