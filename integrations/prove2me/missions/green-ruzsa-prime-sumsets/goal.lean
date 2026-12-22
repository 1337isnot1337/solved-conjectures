import Definitions.Def_Prove2MePrimeDifferences

open scoped Classical

open Prove2MePrimeDifferences

theorem Prove2MePrimeDifferences.asymptotic_count :
    ∃ c : ℕ → ℝ, 0 < c 0 ∧ 0 < c 1 ∧ ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∃ M : ℕ, ∀ m e : ℕ, M ≤ m → e ≤ 1 → (4*m+2*e+1).Prime →
        |(differenceCount (4*m+2*e+1) : ℝ) /
          (((2*m+e : ℕ) : ℝ) * 2^m) - c e| ≤ C * (2 : ℝ)^(-η * m) := by sorry
