import Definitions.Def_Prove2MeHajnalSingularCardinalThreshold

open Prove2MeHajnalSingularCardinalThreshold

theorem Prove2MeHajnalSingularCardinalThreshold.sharp_ordinal_threshold :
    ∀ μ : Cardinal.{0}, μ.IsSingular →
      ((2 : Cardinal.{0}) ^ μ = Order.succ μ →
        ∃ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F ∧
          (∀ A ∈ F, subsetOrderType A = μ.ord) ∧
          ∀ Y : Set (Ground μ), ordinalThreshold μ ≤ subsetOrderType Y →
            Cardinal.mk {A : Set (Ground μ) // A ∈ F ∧ A ⊆ Y} = Order.succ μ) ∧
      (∀ F : Set (Set (Ground μ)), IsAlmostDisjointFamily μ F →
        ∀ γ : Ordinal.{0}, γ < ordinalThreshold μ →
          ∃ Y : Set (Ground μ), subsetOrderType Y = γ ∧
            ∀ B ∈ F, Cardinal.mk (B \ Y : Set (Ground μ)) = μ) := by sorry
