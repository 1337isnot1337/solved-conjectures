import Definitions.Def_Prove2MeLebesgueLengths

open Prove2MeLebesgueLengths

theorem Prove2MeLebesgueLengths.exact_uniform_length (c b : ℝ)
    (hc : 0 ≤ c) (hb : 0 < b) (hb' : b ≤ 2) :
    (∀ n : ℕ, 1 ≤ n → ∀ X : Fin n → ℝ, IsRow X →
      b ≤ superlevelLength X (c * Real.log (n : ℝ))) ↔
    c ≤ (2 - b) / Real.pi := by sorry
