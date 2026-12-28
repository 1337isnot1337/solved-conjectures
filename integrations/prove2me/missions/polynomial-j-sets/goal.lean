import Definitions.Def_Prove2MePolynomialJSplit

open Prove2MePolynomialJSplit

theorem Prove2MePolynomialJSplit.partition_counterexample : ∃ B C : Set ℕ, B ⊆ Set.Ioi 0 ∧ C ⊆ Set.Ioi 0 ∧ Disjoint B C ∧
    PolyJ (B ∪ C) ∧ IsJ B ∧ IsJ C ∧ Avoids B ∧ Avoids C := by sorry
