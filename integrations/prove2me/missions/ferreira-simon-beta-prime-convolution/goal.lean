import Definitions.Def_Prove2MeBetaPrimeConvolution

open Prove2MeBetaPrimeConvolution

open scoped BigOperators

theorem Prove2MeBetaPrimeConvolution.self_convolution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb' : b < 1/2) :
    MeasureTheory.Measure.map (fun x : ℝ × ℝ => x.1 + x.2)
      ((betaPrime a b).prod (betaPrime a b)) =
    MeasureTheory.Measure.map (fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + Real.sqrt (x.2.1/x.2.2)))
      ((betaPrime (2*a) b).prod ((beta a (1/2)).prod (beta b (1/2-b)))) := by sorry
