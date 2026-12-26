import Definitions.Def_Prove2MeLebesgueLengths

open Filter Topology Prove2MeLebesgueLengths

theorem Prove2MeLebesgueLengths.sharp_asymptotic_length (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ =>
      sInf {r : ℝ | ∃ X : Fin n → ℝ, IsRow X ∧
        r = superlevelLength X (c * Real.log (n : ℝ))})
      atTop (𝓝 (max 0 (2 - Real.pi * c))) := by sorry
