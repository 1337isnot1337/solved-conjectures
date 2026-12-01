import Definitions.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

theorem Prove2MeCurgusMascioniFrechet.loss_at_infinity (n : ℕ) (_hn : 2 ≤ n) (a : Fin (n+1) → ℂ) (_ha : a 0 ≠ 0) :
    Filter.Tendsto (fun R : ℝ => sSup
      {d : ℝ | ∃ f : Polynomial ℂ, f.natDegree=n ∧ R ≤ diameter f ∧
        d=bottleneck f (differential a f)}) Filter.atTop
      (nhds (maxShift (differential a) (n-1))) := by sorry
