import Definitions.Def_Prove2MeFixedPerimeter

open Prove2MeFixedPerimeter

open scoped BigOperators

theorem Prove2MeFixedPerimeter.unique_crossover (k : ℕ) (hk : 3 ≤ k) :
    let a := 1 / (2 : ℝ)^(k+1)
    let b := 1 / (4 * (k : ℝ))
    ∃! c : ℝ, a < c ∧ c < b ∧
      (∀ x : ℝ, a < x → x < c → ∃ N : ℕ, ∀ n ≥ N,
        countO (Nat.floor (x*n)) k n < countD (Nat.floor (x*n)) k n) ∧
      (∀ x : ℝ, c < x → x < b → ∃ N : ℕ, ∀ n ≥ N,
        countD (Nat.floor (x*n)) k n < countO (Nat.floor (x*n)) k n) := by sorry
