import Definitions.Def_Prove2MeCardinalBipartization

open Prove2MeCardinalBipartization

open scoped BigOperators

universe u

theorem Prove2MeCardinalBipartization.small_finite_bipartization (ε : ℝ) (hε : 0 < ε) (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (V : Type u) (G : SimpleGraph V),
      (¬ ∃ c : V → κ.out, ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) ∧
      ∀ S : Finset V, S.Nonempty → ∃ c : V → Bool,
        (orderedSameColorEdges G S c : ℝ) < 2 * (S.card : ℝ) ^ (1 + ε) := by sorry
