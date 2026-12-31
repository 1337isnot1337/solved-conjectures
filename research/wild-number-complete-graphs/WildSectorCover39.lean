import WildSectorCatalogue
import Mathlib.Tactic.FinCases

/-! # Reference rows 30 through 39, numbered from zero -/

namespace WildExchange.Sectors.Rows
open Cyclic

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000000

private def hints30 (i : Block) : ℕ :=
  [1,1,1,1,0x898c,1,0x8ba6,1,0xa501,1,1][i.val]?.getD 0

private theorem accepts30 (k : Block) :
    run (rep 30) 15 (secondTest 30) k (hints30 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered30 : Covered 30 :=
  certified (j := 30) hints30 accepts30

private theorem accepts31 (k : Block) :
    run (rep 31) 15 (secondTest 31) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered31 : Covered 31 :=
  certified (j := 31) (fun _ => 1) accepts31

private def hints32 (i : Block) : ℕ :=
  [1,1,1,0x9590,1,0x5ef00e37,1,0x275209473ec8,1,0x8fef,0x9a3a][i.val]?.getD 0

private theorem accepts32 (k : Block) :
    run (rep 32) 15 (secondTest 32) k (hints32 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered32 : Covered 32 :=
  certified (j := 32) hints32 accepts32

private def hints33 (i : Block) : ℕ :=
  [1,1,1,1,1,0xbd05,1,0xbd8c,1,0x8310,1][i.val]?.getD 0

private theorem accepts33 (k : Block) :
    run (rep 33) 15 (secondTest 33) k (hints33 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered33 : Covered 33 :=
  certified (j := 33) hints33 accepts33

private theorem accepts34 (k : Block) :
    run (rep 34) 15 (secondTest 34) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered34 : Covered 34 :=
  certified (j := 34) (fun _ => 1) accepts34

private theorem accepts35 (k : Block) :
    run (rep 35) 15 (secondTest 35) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered35 : Covered 35 :=
  certified (j := 35) (fun _ => 1) accepts35

private theorem accepts36 (k : Block) :
    run (rep 36) 15 (secondTest 36) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered36 : Covered 36 :=
  certified (j := 36) (fun _ => 1) accepts36

private theorem accepts37 (k : Block) :
    run (rep 37) 15 (secondTest 37) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered37 : Covered 37 :=
  certified (j := 37) (fun _ => 1) accepts37

private theorem accepts38 (k : Block) :
    run (rep 38) 15 (secondTest 38) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered38 : Covered 38 :=
  certified (j := 38) (fun _ => 1) accepts38

private def hints39 (i : Block) : ℕ :=
  [1,1,1,0x936a,0x9b1a,0x48659e25,1,1,0x4b360d5b,0xbfaa,0xc00b][i.val]?.getD 0

private theorem accepts39 (k : Block) :
    run (rep 39) 15 (secondTest 39) k (hints39 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered39 : Covered 39 :=
  certified (j := 39) hints39 accepts39

end WildExchange.Sectors.Rows
