import Definitions.Def_Prove2MeDisjointSquareBlocks

open Prove2MeDisjointSquareBlocks

open scoped BigOperators

theorem Prove2MeDisjointSquareBlocks.square_product_families (length : ℕ) (hl : 2 ≤ length) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      Set.Infinite {S : Finset ℕ | S.card = r ∧ DisjointBlocks length S ∧
        IsSquare (∏ a ∈ S, blockProduct length a)} := by sorry
