import Definitions.Def_Prove2MeBigDescentSchurPositivity

open Prove2MeBigDescentSchurPositivity

open scoped BigOperators

theorem Prove2MeBigDescentSchurPositivity.all_avoidance_lengths (n m : ℕ) (hm : 0 < m) :
    ∃ shapes : Finset (List ℕ), (∀ shape ∈ shapes, IsPartition n shape) ∧
      ∃ c : List ℕ → ℕ, ∀ q : ℕ,
        enumerator n m q = ∑ shape ∈ shapes, MvPolynomial.C (c shape) * schur shape q := by sorry
