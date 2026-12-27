import Definitions.Def_Prove2MeErdosReveszLongestHeadRuns

open Prove2MeErdosReveszLongestHeadRuns
open scoped Classical

theorem Prove2MeErdosReveszLongestHeadRuns.longest_head_run_ties
    (k : ℕ → ℕ) (hk : ∀ n : ℕ, 0 < n → 0 < k n) :
    drawLaw {ω | ∀ N : ℕ, ∃ n : ℕ, N < n ∧ k n ≤ longestMultiplicity ω n} =
      if Summable (fun j : ℕ => seriesTerm k (j + 1)) then 0 else 1 := by sorry
