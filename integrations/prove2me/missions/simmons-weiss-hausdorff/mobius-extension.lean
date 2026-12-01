import Definitions.Def_Prove2MeSimmonsWeissHausdorff

open Prove2MeSimmonsWeissHausdorff

open scoped BigOperators

theorem Prove2MeSimmonsWeissHausdorff.mobius_extension (N : ℕ) (_hN : 2 ≤ N) (a b c d : ℝ) (_h : a*d-b*c ≠ 0)
    (_hr : ¬ ProjectivelyRational a b c d) :
    (MeasureTheory.Measure.hausdorffMeasure (dimH (digitSet N)).toReal)
      (((fun x : ℝ => (a*x+b)/(c*x+d)) ''
        {x : ℝ | x ∈ digitSet N ∧ c*x+d ≠ 0}) ∩ badlyApproximable) = 0 := by sorry
