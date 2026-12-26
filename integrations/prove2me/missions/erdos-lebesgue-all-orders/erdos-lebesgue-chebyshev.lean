import Definitions.Def_Prove2MeLebesgueLengths

open Filter Topology Prove2MeLebesgueLengths

theorem Prove2MeLebesgueLengths.chebyshev_not_extremal (c : ℝ)
    (hc : 0 < c) (hc' : c < 2 / Real.pi) :
    let t := Real.pi * c / 2
    let a := (1 - t ^ 2) / (1 + t ^ 2)
    let shifted := 4 / Real.pi * Real.arcsin (Real.sqrt a)
    let roots := 4 / Real.pi * Real.arccos t
    let lengthAt := fun (b : ℝ) (n : ℕ) =>
      superlevelLength (levelRow n b) (c * Real.log (n : ℝ))
    (∀ n : ℕ, 0 < n → IsRow (levelRow n a) ∧ IsRow (levelRow n 0) ∧ roots ≤ lengthAt 0 n) ∧
    Tendsto (lengthAt a) atTop (𝓝 shifted) ∧
    Tendsto (lengthAt 0) atTop (𝓝 roots) ∧
    shifted < roots := by sorry
