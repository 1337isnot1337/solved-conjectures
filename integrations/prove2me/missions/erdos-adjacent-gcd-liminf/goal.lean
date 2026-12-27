import Mathlib

open scoped ENNReal

theorem Prove2MeErdosAdjacentGcd.exact_liminf :
    ∃ a : Equiv.Perm ℕ+,
      Filter.liminf (fun i : ℕ+ =>
        (Nat.gcd (a i : ℕ) (a (i + 1) : ℕ) : ℝ≥0∞) / ((i : ℕ) : ℝ≥0∞))
        Filter.atTop = (125 : ℝ≥0∞) / 248 := by sorry
