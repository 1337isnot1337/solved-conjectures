import Definitions.Def_Prove2MeZhuJacobiStirling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Prove2MeZhuJacobiStirling
open scoped BigOperators

theorem solution {R : Type*} [CommRing R] (a b x : R) :
    (Matrix.of (fun i j : Fin 3 => row a b x (i.val + j.val))).det =
      2 * x ^ 3 * ((a + b) * (2 * a + b) * (3 * a + b) - 2 * a ^ 2 * x) := by
  norm_num [Matrix.det_fin_three, Matrix.of_apply, row, entry, Finset.sum_range_succ]
  ring
