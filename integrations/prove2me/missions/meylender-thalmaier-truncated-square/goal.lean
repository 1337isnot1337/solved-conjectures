import Definitions.Def_Prove2MeMeylenderThalmaierTruncatedSquare

open Prove2MeMeylenderThalmaierTruncatedSquare

open scoped BigOperators

theorem Prove2MeMeylenderThalmaierTruncatedSquare.better_near_boundary (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ b₀ : ℝ, b₀ < 1 ∧ ∀ b : ℝ, 0 < b → b₀ < b → b < 1 →
      coverScale a b (parallelogram a)=1 ∧
      inverseRatio a b (parallelogram a)=(2-a*b)/(2-a) ∧
      inverseRatio a b (parallelogram a) < trapezoidInverse a b := by sorry
