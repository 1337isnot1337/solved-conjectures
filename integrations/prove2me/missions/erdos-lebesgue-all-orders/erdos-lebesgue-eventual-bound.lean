import Definitions.Def_Prove2MeLebesgueLengths

open Prove2MeLebesgueLengths

theorem Prove2MeLebesgueLengths.uniform_eventual_bound (d : ℝ)
    (hd : 0 < d) (hd' : d < Real.eulerMascheroniConstant - 1 / 2) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ X : Fin n → ℝ, IsRow X →
      ∀ u : ℝ, 0 < u →
        2 - Real.pi * u / (Real.log (n : ℝ) + d) ≤ superlevelLength X u := by sorry
