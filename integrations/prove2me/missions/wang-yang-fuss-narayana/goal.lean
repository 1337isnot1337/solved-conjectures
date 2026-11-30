import Definitions.Def_Prove2MeFussNarayana

open Prove2MeFussNarayana

open scoped BigOperators

theorem Prove2MeFussNarayana.fuss_narayana_conjecture {m : ℕ} (hm : 2 ≤ m) :
    TotallyNonnegative (matB m) ∧
    TotallyNonnegative (matA m) ∧
    TotallyNonnegative (matBRev m) ∧
    TotallyNonnegative (matARev m) ∧
    IsStrictlyTotallyPos (matBSquare m) ∧
    IsStrictlyTotallyPos (matASquare m) := by sorry
