import Definitions.Def_Prove2MePlacticCentralizerMode

open Prove2MePlacticCentralizerMode

open scoped BigOperators

theorem Prove2MePlacticCentralizerMode.every_mode_limit :
    ∀ u v : ℕ → ℕ,
      (∀ n : ℕ, 2 ≤ n → u n < n ∧ ∀ k < n, row n k ≤ row n (u n)) →
      (∀ n : ℕ, 2 ≤ n → v n ≤ n ∧ ∀ k ≤ n, packedCount n k ≤ packedCount n (v n)) →
      Filter.Tendsto (fun n : ℕ => (u n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) ∧
      Filter.Tendsto (fun n : ℕ => (v n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) := by sorry
