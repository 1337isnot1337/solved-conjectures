import Definitions.Def_Prove2MeRecurringTies

open Prove2MeRecurringTies

theorem Prove2MeRecurringTies.infinite_ties (S : Finset ℤ) (p : ℤ → ℝ)
    (hn : ∀ z, 0 ≤ p z) (hs : ∀ z ∉ S, p z = 0) (ht : ∑ z ∈ S, p z = 1)
    (hi : {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Infinite) :
    (∀ z, p z = p (-z)) ∧ ∀ n : ℕ, 0 < n → imbalance S p n = 0 := by sorry
