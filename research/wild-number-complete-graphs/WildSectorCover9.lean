import WildSectorCatalogue
import Mathlib.Tactic.FinCases

/-! # Reference rows 0 through 9, numbered from zero -/

namespace WildExchange.Sectors.Rows
open Cyclic

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000000

private theorem accepts0 (k : Block) :
    run (rep 0) 15 (secondTest 0) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered0 : Covered 0 :=
  certified (j := 0) (fun _ => 1) accepts0

private theorem accepts1 (k : Block) :
    run (rep 1) 15 (secondTest 1) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered1 : Covered 1 :=
  certified (j := 1) (fun _ => 1) accepts1

private def hints2 (i : Block) : ℕ :=
  [1,1,1,0x8000,0x8294,1,1,1,0x8528,1,1][i.val]?.getD 0

private theorem accepts2 (k : Block) :
    run (rep 2) 15 (secondTest 2) k (hints2 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered2 : Covered 2 :=
  certified (j := 2) hints2 accepts2

private def hints3 (i : Block) : ℕ :=
  [1,1,1,0x87bc,1,1,0x8379,1,0x8a50,1,1][i.val]?.getD 0

private theorem accepts3 (k : Block) :
    run (rep 3) 15 (secondTest 3) k (hints3 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered3 : Covered 3 :=
  certified (j := 3) hints3 accepts3

private def hints4 (i : Block) : ℕ :=
  [1,1,1,0x8ce4,0x8f78,0x920c,0x94a0,0x8f0a,0x9432,0x96c6,0x919e][i.val]?.getD 0

private theorem accepts4 (k : Block) :
    run (rep 4) 15 (secondTest 4) k (hints4 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered4 : Covered 4 :=
  certified (j := 4) hints4 accepts4

private def hints5 (i : Block) : ℕ :=
  [1,1,1,1,1,0x876a,1,0x8242,1,1,0x84d6][i.val]?.getD 0

private theorem accepts5 (k : Block) :
    run (rep 5) 15 (secondTest 5) k (hints5 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered5 : Covered 5 :=
  certified (j := 5) hints5 accepts5

private def hints6 (i : Block) : ℕ :=
  [1,1,1,0x9734,0x950f,0x99c8,0x9055,0x9c5c,0x9ef0,0xa184,0xa26a][i.val]?.getD 0

private theorem accepts6 (k : Block) :
    run (rep 6) 15 (secondTest 6) k (hints6 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered6 : Covered 6 :=
  certified (j := 6) hints6 accepts6

private theorem accepts7 (k : Block) :
    run (rep 7) 15 (secondTest 7) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered7 : Covered 7 :=
  certified (j := 7) (fun _ => 1) accepts7

private def hints8 (i : Block) : ℕ :=
  [1,1,1,1,1,0xa418,1,1,1,0xa6ac,0xa7a9][i.val]?.getD 0

private theorem accepts8 (k : Block) :
    run (rep 8) 15 (secondTest 8) k (hints8 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered8 : Covered 8 :=
  certified (j := 8) hints8 accepts8

private theorem accepts9 (k : Block) :
    run (rep 9) 15 (secondTest 9) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered9 : Covered 9 :=
  certified (j := 9) (fun _ => 1) accepts9

end WildExchange.Sectors.Rows
