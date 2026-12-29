-- Statement interface from Prove2Me. This file contains a placeholder.
-- Separate accepted proof and source credit at https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#imported-statements
-- https://prove2.me/theorems/948bc60f-9e68-5d35-b2ab-2b8b95c1be44?view=graph by @vincentmele (Apache-2.0).
import Mathlib
import Definitions.Def_Prove2MeLiChromaticCoefficient_SC_defs
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedVariables false
set_option maxErrors 100000
set_option Elab.async false
open Prove2MeLiChromaticCoefficient
open Prove2MeLiChromaticCoefficient.SC
open MvPolynomial
open scoped BigOperators
open Prove2MeLiChromaticCoefficient.SC.LiNegativeCoefficient

theorem Prove2MeLiChromaticCoefficient.SC.LiNegativeCoefficient.coefficient_eq (i : Fin 5) : coefficient i = values i := by sorry
