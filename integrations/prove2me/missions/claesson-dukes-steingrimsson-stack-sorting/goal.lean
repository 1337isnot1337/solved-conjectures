import Definitions.Def_Prove2MeStackSortingPassCount

open Prove2MeStackSortingPassCount

open scoped BigOperators

theorem Prove2MeStackSortingPassCount.count_at_most_n_minus_five (n : ℕ) (hn : 8 ≤ n) :
    (60 : ℤ) * sortedCount n (n - 5) =
      ((n - 5).factorial : ℤ) * countPolynomial n := by sorry
