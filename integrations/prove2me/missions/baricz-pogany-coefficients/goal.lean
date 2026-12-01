import Definitions.Def_Prove2MeBariczPogany

open Prove2MeBariczPogany

open scoped BigOperators

theorem Prove2MeBariczPogany.positivity_and_bound (ν : ℝ) (n : ℕ) (_hν : |ν| < 1/2) (_hn : 2 ≤ n) :
    let a := ν+1/2
    let lower := ((n-1 : ℕ) : ℝ)*raw ν (n-1)
    0 < lower ∧ lower ≤ PowerSeries.coeff n (quotient ν) - a^n := by sorry
