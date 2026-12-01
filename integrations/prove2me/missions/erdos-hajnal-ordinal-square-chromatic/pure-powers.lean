import Definitions.Def_Prove2MeErdosHajnalMixedOrdinalChromatic

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.pure_powers (μ κ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (hReg : κ.IsRegular) (τ : Ordinal) (hτ : τ.card=κ) :
    OrdinalWitness τ μ κ ↔ CardinalWitness κ μ κ ∧
      ∃ d : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d := by sorry
