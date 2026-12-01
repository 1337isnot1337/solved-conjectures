import Definitions.Def_Prove2MeCoffeySmith

open Prove2MeCoffeySmith

open scoped BigOperators

theorem Prove2MeCoffeySmith.dyadic_energy_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Finset.Icc N (2*N), (coeff n)^2) ≤
        C*(N : ℝ)^((-1 : ℝ)/2)*(Real.log ((N : ℝ)+2))^3 := by sorry
