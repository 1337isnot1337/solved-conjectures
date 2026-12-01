import Definitions.Def_Prove2MeWeltonCompleteFactorLowerGP

open Prove2MeWeltonCompleteFactorLowerGP

open scoped BigOperators

theorem Prove2MeWeltonCompleteFactorLowerGP.complete_factor_gap (M : ℕ) (hM : 7 ≤ M) :
    ∃ H : SimpleGraph (Fin (6+6*M)), H.Connected ∧
      (∀ S : Finset (Fin M), MaximalGP (⊤ : SimpleGraph (Fin M)) S → S.card=M) ∧
      (∀ S : Finset (Fin (6+6*M)), MaximalGP H S → M ≤ S.card) ∧
      ∃ S : Finset (Fin M × Fin (6+6*M)), MaximalGP (Cart ⊤ H) S ∧ S.card=6 := by sorry
