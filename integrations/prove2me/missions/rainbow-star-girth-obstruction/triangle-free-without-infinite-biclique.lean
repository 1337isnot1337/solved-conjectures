import Definitions.Def_Prove2MeRainbowStarGirth

open Prove2MeRainbowStarGirth

open scoped BigOperators

theorem Prove2MeRainbowStarGirth.triangle_free_without_infinite_biclique :
    ∃ (G : SimpleGraph ℕ) (label : Sym2 ℕ → ℕ),
      NoCycle G 3 ∧ (∀ k : ℕ, RainbowStar (C := Fin k) G label) ∧
      ¬ ∃ (a b : ℕ ↪ ℕ), ∀ i j, G.Adj (a i) (b j) := by sorry
