import Definitions.Def_Prove2MePositiveFive

open Prove2MePositiveFive

theorem Prove2MePositiveFive.all_orders (n : ℕ) (hn : 13 ≤ n)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2*n))
    (hcard : n + fibCount n < A.card) : hasSums A := by sorry
