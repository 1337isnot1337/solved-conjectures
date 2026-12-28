import Definitions.Def_Prove2MeGapDeficiency

open Prove2MeGapDeficiency

open MeasureTheory Filter

theorem Prove2MeGapDeficiency.uniform_proximity (q : ℝ) (hq : 1 < q) : ∃ B : ℝ, 0 < B ∧
    ∀ (a : ℕ → ℂ) (n : ℕ → ℕ), Gaps q n →
    ∀ f : ℂ → ℂ, Expansion f a n →
      Tendsto (growth f) (nhdsWithin 1 (Set.Iio 1)) atTop →
        ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ r : ℝ, s < r → r < 1 →
          ∀ (w : ℂ) (δ : ℝ), 0 < δ → proximity f r w δ ≤ B := by sorry
