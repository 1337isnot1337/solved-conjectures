import Definitions.Def_Prove2MeKauersKoutschan

open Prove2MeKauersKoutschan

open scoped BigOperators

theorem Prove2MeKauersKoutschan.original_order_eight (n : ℕ) :
    ∑ i : Fin 9, coefficient i (n : ℤ)*(count (n+i.val) : ℤ) = 0 := by sorry
