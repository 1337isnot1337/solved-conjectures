-- Statement interface from Prove2Me. This file contains a placeholder.
-- Separate accepted proof and source credit at https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#imported-statements
-- https://prove2.me/theorems/01a61f3e-170b-56d7-bede-82c295263553?view=graph by @vincentmele (Apache-2.0).
import Mathlib
import Definitions.Def_Prove2MeLiChromaticCoefficient_SC_defs
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedVariables false
set_option maxErrors 100000
set_option Elab.async false
open Prove2MeLiChromaticCoefficient
open Prove2MeLiChromaticCoefficient.SC
open Prove2MeLiChromaticCoefficient.SC.LiFinal
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Prove2MeLiChromaticCoefficient.SC.LiFinal.all_partition_types (p : List Nat) (hp : IsPartitionOf 31 p) :
    ConnectedPartitionType p := by sorry
