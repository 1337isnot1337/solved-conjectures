import Definitions.Def_Prove2MeContinuumRainbow

open Prove2MeContinuumRainbow

open scoped BigOperators

theorem Prove2MeContinuumRainbow.continuum_rainbow_stars (n : ℕ) (hn : 0 < n) :
    ∃ (G : SimpleGraph ℝ) (label : Sym2 ℝ → ℝ),
      (∀ i : ℕ, 1 ≤ i → i ≤ n → NoCycle G (2*i+1)) ∧
      RainbowStar (C := ℕ) G label := by sorry
