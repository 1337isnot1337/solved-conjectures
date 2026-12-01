import Definitions.Def_Prove2MeCKSMacdonald

open Prove2MeCKSMacdonald

open scoped BigOperators

theorem Prove2MeCKSMacdonald.base_counterexample :
    ∃ F : FunctionFamily 6,
      HallFamily 6 6 (macWeight (1/10) (9/10)) F ∧
      Outside (fun p x => F p (pad x)) [4,2] [4,1,1] := by sorry
