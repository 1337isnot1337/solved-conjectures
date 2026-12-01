import Definitions.Def_Prove2MeZhuJacobiStirling

open Prove2MeZhuJacobiStirling

open scoped BigOperators

theorem Prove2MeZhuJacobiStirling.determinant_formula {R : Type*} [CommRing R] (a b x : R) :
    (Matrix.of (fun i j : Fin 3 => row a b x (i.val+j.val))).det =
      2*x^3*((a+b)*(2*a+b)*(3*a+b)-2*a^2*x) := by sorry
