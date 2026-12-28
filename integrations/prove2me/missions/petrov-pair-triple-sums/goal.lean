import Definitions.Def_Prove2MePetrovSums

open Prove2MePetrovSums

theorem Prove2MePetrovSums.pairs_triples (A : Finset ℤ) (h : 6 ≤ A.card) :
    W A 2 ≤ W A 3 ∧ (W A 2 = W A 3 ↔ A.card = 6 ∧
      ∃ x i j : ℤ, 0 < i ∧ 0 < j ∧
        A = {x, x+i, x+i+j, x+3*i+j, x+3*i+2*j, x+4*i+2*j}) := by sorry
