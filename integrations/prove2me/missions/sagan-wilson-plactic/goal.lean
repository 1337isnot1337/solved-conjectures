import Definitions.Def_Prove2MePlacticCentralizerStability

open Prove2MePlacticCentralizerStability

open scoped BigOperators

theorem Prove2MePlacticCentralizerStability.alphabet_only_threshold (u v : List ℕ) (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    (k l : ℕ) (hk : cutoff u ≤ k) (hl : cutoff u ≤ l) :
    Commutes v (power u k) ↔ Commutes v (power u l) := by sorry
