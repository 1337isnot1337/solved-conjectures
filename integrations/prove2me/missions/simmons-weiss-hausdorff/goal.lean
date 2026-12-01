import Definitions.Def_Prove2MeSimmonsWeissHausdorff

open Prove2MeSimmonsWeissHausdorff

open scoped BigOperators

theorem Prove2MeSimmonsWeissHausdorff.irrational_translation (N : ℕ) (_hN : 2 ≤ N) (θ : ℝ) (_hθ : Irrational θ) :
    (MeasureTheory.Measure.hausdorffMeasure (dimH (digitSet N)).toReal)
      (((fun x : ℝ => x+θ) '' digitSet N) ∩ badlyApproximable) = 0 := by sorry
