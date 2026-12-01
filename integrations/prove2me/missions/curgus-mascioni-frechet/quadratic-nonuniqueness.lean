import Definitions.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

theorem Prove2MeCurgusMascioniFrechet.quadratic_nonuniqueness :
    let T := differential (n:=2) ![(1:ℂ), 0, 1/2]
    maxShift T 2=1 ∧
    ∀ w ∈ Set.Icc (0 : ℝ) 1,
      let f : Polynomial ℂ := Polynomial.X^2-Polynomial.C (w : ℂ)
      bottleneck f (T f)=1 ∧ diameter f=2*Real.sqrt w := by sorry
