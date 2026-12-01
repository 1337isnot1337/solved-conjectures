import Definitions.Def_Prove2MePermutationDigraphGP

open Prove2MePermutationDigraphGP

open scoped BigOperators

theorem Prove2MePermutationDigraphGP.strict_improvement (k d : ℕ) (hk : 3 ≤ k) (hd : 2*k ≤ d) :
    3*(k+d-3).descFactorial (k-1) ≤ gp (Arc k (k+d)) ∧
    2*(k+d-2).descFactorial (k-1) < gp (Arc k (k+d)) := by sorry
