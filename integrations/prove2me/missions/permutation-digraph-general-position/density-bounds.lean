import Definitions.Def_Prove2MePermutationDigraphGP

open Prove2MePermutationDigraphGP

open scoped BigOperators

theorem Prove2MePermutationDigraphGP.density_bounds (k d : ℕ) (hk : 3 ≤ k) (hd : 2*k ≤ d) :
    let density := (gp (Arc k (k+d)) : ℝ)/((k+d).descFactorial k : ℝ)
    (2 : ℝ)/(3*Real.exp 1*k) ≤ density ∧ density ≤ 2/(2*k+1) := by sorry
