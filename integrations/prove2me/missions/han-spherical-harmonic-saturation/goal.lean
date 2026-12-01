import Definitions.Def_Prove2MeHanSphericalHarmonics

open Prove2MeHanSphericalHarmonics

open scoped BigOperators

theorem Prove2MeHanSphericalHarmonics.simultaneous_bases (n : ℕ) (hn : 2 ≤ n) :
    ∃ size : ℕ → ℕ, ∃ b : ∀ k : ℕ, Fin (size k) → Poly n,
      (∀ k : ℕ, 1 ≤ k → BasisOf k (b k)) ∧
      ∀ p : ENNReal, 2 < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (size k),
          c*(k : ℝ)^(exponent n p) ≤ harmonicNorm (b k i) p ∧
          harmonicNorm (b k i) p ≤ C*(k : ℝ)^(exponent n p) := by sorry
