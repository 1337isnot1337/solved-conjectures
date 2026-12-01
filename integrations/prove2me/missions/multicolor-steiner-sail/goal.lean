import Definitions.Def_Prove2MeMulticolorSteinerSails

open Prove2MeMulticolorSteinerSails

open scoped BigOperators

theorem Prove2MeMulticolorSteinerSails.random_steiner_density (t : ℕ) (ht : 1 ≤ t) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n%6=1 ∨ n%6=3) → 1-ε ≤ goodFraction n t δ c := by sorry
