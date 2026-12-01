import Definitions.Def_Prove2MeZhuJacobiStirling

open Prove2MeZhuJacobiStirling

open scoped BigOperators

theorem Prove2MeZhuJacobiStirling.negative_coefficient :
    (minor (fun i : Fin 3 => i.val) (fun j : Fin 3 => j.val)).coeff
      (Finsupp.single 0 2 + Finsupp.single 2 4) = -4 ∧ ¬ CoefficientwisePositive := by sorry
