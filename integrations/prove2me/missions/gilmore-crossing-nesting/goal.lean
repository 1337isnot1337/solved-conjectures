import Definitions.Def_Prove2MeGilmoreWeightedMatchings

open Prove2MeGilmoreWeightedMatchings

open scoped BigOperators

theorem Prove2MeGilmoreWeightedMatchings.weighted_first_column (R : Type) [CommSemiring R] (n : ℕ) (hn : 2 ≤ n) (r s mu : R) :
    firstColumn n hn r s mu = matchingWeight (2*(n-1)) r s mu := by sorry
