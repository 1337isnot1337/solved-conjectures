import Definitions.Def_Prove2MeErdosHajnalCountableCliques

open Prove2MeErdosHajnalCountableCliques

theorem Prove2MeErdosHajnalCountableCliques.ch_universality_and_sharp_cutoff :
    (Cardinal.mk (Set ℕ) = Cardinal.aleph 1 →
      ∃ G : PairMarking 2 omegaOne, AvoidsOmegaPlusTwo G ∧
        ∀ S : Set (Below omegaOne), ¬ S.Countable →
          ∀ α : Ordinal.{0}, α < omegaOne →
            HasClique G S α (· ≠ none) ∧
            ∀ H : PairMarking 2 α, AvoidsOmegaPlusTwo H → ContainsInduced G S H) ∧
    (∀ (k : ℕ) (G : PairMarking k omegaOne),
      (∀ S : Set (Below omegaOne), ¬ S.Countable →
        ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, G x y h ≠ none) →
      ∃ c : Fin k, HasClique G Set.univ (Ordinal.omega 0 + 1) (· = some c)) := by sorry
