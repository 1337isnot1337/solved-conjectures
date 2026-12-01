import Definitions.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

theorem Prove2MeCurgusMascioniFrechet.attainment (n : ℕ) (_hn : 1 ≤ n) (a : Fin (n+1) → ℂ) (_ha : a 0 ≠ 0) :
    ∃ f : Polynomial ℂ, 0 < f.natDegree ∧ f.natDegree ≤ n ∧
      bottleneck f (differential a f) = maxShift (differential a) n := by sorry
