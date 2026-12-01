import Definitions.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

theorem Prove2MeCurgusMascioniFrechet.cubic_example :
    let T := differential (n:=3) ![(1:ℂ),2/3,2/9,-4/27]
    maxShift T 3=2 ∧
    ∀ f : Polynomial ℂ, 0 < f.natDegree → f.natDegree ≤ 3 →
      (bottleneck f (T f)=2 ↔ ∃ c b : ℂ, c ≠ 0 ∧
        f=Polynomial.C c*((Polynomial.X-Polynomial.C b-1)^2*
          (Polynomial.X-Polynomial.C b+1))) := by sorry
