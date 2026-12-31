import WildSectorCatalogue
import Mathlib.Tactic.FinCases

/-! # Reference rows 10 through 19, numbered from zero -/

namespace WildExchange.Sectors.Rows
open Cyclic

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000000

private theorem accepts10 (k : Block) :
    run (rep 10) 15 (secondTest 10) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered10 : Covered 10 :=
  certified (j := 10) (fun _ => 1) accepts10

private def hints11 (i : Block) : ℕ :=
  [1,1,1,1,0x508b1e82,0xa340,0x995a,0xa3aa,0x9132,0x4df715ec,1][i.val]?.getD 0

private theorem accepts11 (k : Block) :
    run (rep 11) 15 (secondTest 11) k (hints11 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered11 : Covered 11 :=
  certified (j := 11) hints11 accepts11

private theorem accepts12 (k : Block) :
    run (rep 12) 15 (secondTest 12) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered12 : Covered 12 :=
  certified (j := 12) (fun _ => 1) accepts12

private def hints13 (i : Block) : ℕ :=
  [1,1,1,1,0x8c76,1,0x89e2,1,0x8453,1,1][i.val]?.getD 0

private theorem accepts13 (k : Block) :
    run (rep 13) 15 (secondTest 13) k (hints13 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered13 : Covered 13 :=
  certified (j := 13) hints13 accepts13

private def hints14 (i : Block) : ℕ :=
  [1,1,1,1,1,0xa885,1,0xa8d2,1,0xa63e,1][i.val]?.getD 0

private theorem accepts14 (k : Block) :
    run (rep 14) 15 (secondTest 14) k (hints14 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered14 : Covered 14 :=
  certified (j := 14) hints14 accepts14

private theorem accepts15 (k : Block) :
    run (rep 15) 15 (secondTest 15) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered15 : Covered 15 :=
  certified (j := 15) (fun _ => 1) accepts15

private theorem accepts16 (k : Block) :
    run (rep 16) 15 (secondTest 16) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered16 : Covered 16 :=
  certified (j := 16) (fun _ => 1) accepts16

private theorem accepts17 (k : Block) :
    run (rep 17) 15 (secondTest 17) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered17 : Covered 17 :=
  certified (j := 17) (fun _ => 1) accepts17

private def hints18 (i : Block) : ℕ :=
  [1,1,1,0xa940,0xabd4,0xae68,0xacb0,0xb0fc,0xb390,0xb624,0xb8b8][i.val]?.getD 0

private theorem accepts18 (k : Block) :
    run (rep 18) 15 (secondTest 18) k (hints18 k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered18 : Covered 18 :=
  certified (j := 18) hints18 accepts18

private theorem accepts19 (k : Block) :
    run (rep 19) 15 (secondTest 19) k 1 ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem covered19 : Covered 19 :=
  certified (j := 19) (fun _ => 1) accepts19

end WildExchange.Sectors.Rows
