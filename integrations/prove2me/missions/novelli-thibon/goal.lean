import Definitions.Def_Prove2MeNovelliThibonMonomialProduct

open Prove2MeNovelliThibonMonomialProduct

open scoped BigOperators

theorem Prove2MeNovelliThibonMonomialProduct.monomial_product (n : ℕ) (hn : 1 ≤ n) (μ : Shape n) (hμ : Partition μ) :
    ∃ c : Shape n → (Exponent n →₀ ℤ), IsSchurExpansion μ c ∧
      ∀ shape : Shape n, Partition shape →
        (∑ e ∈ (c shape).support, c shape e*e.1)=(rowPairs μ : ℤ)*(verticalTableaux shape : ℤ) ∧
        ∀ j : Fin n, (∑ e ∈ (c shape).support, c shape e*e.2 j)=
          (rowSize μ (j.val+1) : ℤ)*(verticalTableaux shape : ℤ) := by sorry
