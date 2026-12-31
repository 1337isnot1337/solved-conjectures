import WildSectorCatalogue
import Mathlib.Tactic.FinCases

/-! # Reference rows 20 through 29, numbered from zero -/

namespace WildExchange.Sectors.Rows
open Cyclic

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000000

private theorem accepts20 (k : Block) :
    run (rep 20) 15 (secondTest 20) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered20 : Covered 20 :=
  certified (j := 20) (fun _ => 1) accepts20

private def hints21 (i : Block) : ℕ :=
  [1,1,1,1,1,0x8163,1,0x86ea,1,1,0xa4a2][i.val]?.getD 0

private theorem accepts21 (k : Block) :
    run (rep 21) 15 (secondTest 21) k (hints21 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered21 : Covered 21 :=
  certified (j := 21) hints21 accepts21

private theorem accepts22 (k : Block) :
    run (rep 22) 15 (secondTest 22) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered22 : Covered 22 :=
  certified (j := 22) (fun _ => 1) accepts22

private def hints23 (i : Block) : ℕ :=
  [1,1,1,1,1,0x83f7,1,1,1,0xbb4c,0xbc4d][i.val]?.getD 0

private theorem accepts23 (k : Block) :
    run (rep 23) 15 (secondTest 23) k (hints23 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered23 : Covered 23 :=
  certified (j := 23) hints23 accepts23

private def hints24 (i : Block) : ℕ :=
  [1,1,1,0x8622,0xa570,1,1,1,0x8081,1,1][i.val]?.getD 0

private theorem accepts24 (k : Block) :
    run (rep 24) 15 (secondTest 24) k (hints24 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered24 : Covered 24 :=
  certified (j := 24) hints24 accepts24

private theorem accepts25 (k : Block) :
    run (rep 25) 15 (secondTest 25) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered25 : Covered 25 :=
  certified (j := 25) (fun _ => 1) accepts25

private def hints26 (i : Block) : ℕ :=
  [1,1,1,0x8ac1,1,1,0xa5da,1,0x88bc,1,1][i.val]?.getD 0

private theorem accepts26 (k : Block) :
    run (rep 26) 15 (secondTest 26) k (hints26 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered26 : Covered 26 :=
  certified (j := 26) hints26 accepts26

private theorem accepts27 (k : Block) :
    run (rep 27) 15 (secondTest 27) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered27 : Covered 27 :=
  certified (j := 27) (fun _ => 1) accepts27

private theorem accepts28 (k : Block) :
    run (rep 28) 15 (secondTest 28) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered28 : Covered 28 :=
  certified (j := 28) (fun _ => 1) accepts28

private theorem accepts29 (k : Block) :
    run (rep 29) 15 (secondTest 29) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered29 : Covered 29 :=
  certified (j := 29) (fun _ => 1) accepts29

end WildExchange.Sectors.Rows
