import Definitions.Def_Prove2MeEkhadZeilbergerMostUnfairBet

open Prove2MeEkhadZeilbergerMostUnfairBet

open scoped BigOperators

theorem Prove2MeEkhadZeilbergerMostUnfairBet.leading_advantage (q k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (A B : Word q k) (hAB : A ≠ B) :
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => Real.sqrt n * gap A B n) Filter.atTop (nhds L) ∧
      L ≤ optimum q k ∧ (L=optimum q k ↔ Maximizer A B) := by sorry
