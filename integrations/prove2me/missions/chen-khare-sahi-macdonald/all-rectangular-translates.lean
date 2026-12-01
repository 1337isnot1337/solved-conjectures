import Definitions.Def_Prove2MeCKSMacdonald

open Prove2MeCKSMacdonald

open scoped BigOperators

theorem Prove2MeCKSMacdonald.all_rectangular_translates (r : ℕ) :
    ∃ F : FunctionFamily (6+3*r),
      HallFamily (6+3*r) (6+3*r) (macWeight (1/10) (9/10)) F ∧
      Outside (fun p x => F p (pad x))
        ([r+4,r+2,r].filter (0<·)) [r+4,r+1,r+1] := by sorry
