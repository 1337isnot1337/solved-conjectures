import Definitions.Def_Prove2MeSymmetricFourTileDensity

open Prove2MeSymmetricFourTileDensity

open scoped BigOperators

theorem Prove2MeSymmetricFourTileDensity.packing_and_covering_formula (a b : ℕ) (ha : 0 < a) (hb : a < b) (hcoprime : Nat.Coprime a b) :
    let T := tile a b
    let P := (a : ℝ)*b+b-a
    let Q := (a : ℝ)*b+b+a
    if Odd a ∧ Odd b then
      packing T = (P-1)/(4*P) ∧ covering T = (Q+1)/(4*Q)
    else packing T = 1/4 ∧ covering T = 1/4 := by sorry
