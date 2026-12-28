import Definitions.Def_Prove2MeGapLowerGrowth

open Prove2MeGapLowerGrowth

open MeasureTheory Filter

theorem Prove2MeGapLowerGrowth.arbitrarily_small (q : ℝ) (hq : 1 < q) (a : ℕ → ℂ) (n : ℕ → ℕ) (hn : Gaps q n)
    (f : ℂ → ℂ) (hf : Expansion f a n)
    (hm : Tendsto (largest a n) (nhdsWithin 1 (Set.Iio 1)) atTop) :
    ∀ᵐ t : ℝ ∂volume.restrict (Set.Ico 0 (2 * Real.pi)),
      ∀ ε : ℝ, 0 < ε → ∀ s : ℝ, s < 1 →
        ∃ r : ℝ, 0 < r ∧ s < r ∧ r < 1 ∧ ‖f (r * arc t)‖ < ε * largest a n r := by sorry
