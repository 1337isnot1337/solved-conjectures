import Definitions.Def_Prove2MeLiChromaticCoefficient

open Prove2MeLiChromaticCoefficient

open scoped BigOperators

theorem Prove2MeLiChromaticCoefficient.literal_tree_and_coefficients :
    witness.IsTree ∧ degree 0=4 ∧ degree 8=3 ∧
    (∀ v : Fin 31, v ≠ 0 → degree v < 4) ∧
    Set.ncard {u : Fin 31 | witness.Adj 0 u ∧ degree u=1}=1 ∧
    (∀ shape : Multiset ℕ, shape.sum=31 → (∀ k ∈ shape, 0 < k) → ∃ P, ConnectedPartition P ∧ sizes P=shape) ∧
    Set.ncard {P | ConnectedPartition P ∧ sizes P=triplePairs}=8 ∧
    ∃ c : Multiset ℕ →₀ ℤ, Expansion c ∧ c triplePairs=29 ∧ c eightPairsFiveTriples = -6304 := by sorry
