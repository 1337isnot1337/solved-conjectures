import Definitions.Def_Prove2MeErdosHajnalMixedOrdinalChromatic

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders (μ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (τ : Ordinal)
    (hτ : τ.card=Order.succ (Order.succ μ)) :
    let lambdaCard := Order.succ μ
    let κ := Order.succ lambdaCard
    OrdinalWitness τ μ lambdaCard ↔ CardinalWitness κ μ lambdaCard ∧
      ∃ d e : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d*(lambdaCard.ord)^e := by sorry
