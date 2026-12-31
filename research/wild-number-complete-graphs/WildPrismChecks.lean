import WildPrismLayout
import Mathlib.Tactic.FinCases

/-! # All 1,029 individual matching tests, in small batches -/

namespace WildExchange.Prisms

private def nRow (i : Fin 6) (k : Fin 50) : Fin 300 :=
  ⟨50 * i.val + k.val, by omega⟩

set_option maxHeartbeats 16000000

private theorem nRow0 : ∀ k, correct (normal (nRow 0 k)) = true := by
  decide +kernel

private theorem nRow1 : ∀ k, correct (normal (nRow 1 k)) = true := by
  decide +kernel

private theorem nRow2 : ∀ k, correct (normal (nRow 2 k)) = true := by
  decide +kernel

private theorem nRow3 : ∀ k, correct (normal (nRow 3 k)) = true := by
  decide +kernel

private theorem nRow4 : ∀ k, correct (normal (nRow 4 k)) = true := by
  decide +kernel

private theorem nRow5 : ∀ k, correct (normal (nRow 5 k)) = true := by
  decide +kernel

theorem check_normal : ∀ n, correct (normal n) = true := by
  intro x
  let r : Fin 6 := ⟨x.val / 50, by omega⟩
  let d : Fin 50 := ⟨x.val % 50, by omega⟩
  have eq : x = nRow r d := by
    apply Fin.ext
    simp only [r,d,nRow]
    omega
  rw [eq]
  generalize r = a
  fin_cases a
  · exact nRow0 d
  · exact nRow1 d
  · exact nRow2 d
  · exact nRow3 d
  · exact nRow4 d
  · exact nRow5 d

private def sRow (i : Fin 9) (k : Fin 81) : Fin 729 :=
  ⟨81 * i.val + k.val, by omega⟩

set_option maxHeartbeats 16000000

private theorem sRow0 : ∀ k, correct (special (sRow 0 k)) = true := by
  decide +kernel

private theorem sRow1 : ∀ k, correct (special (sRow 1 k)) = true := by
  decide +kernel

private theorem sRow2 : ∀ k, correct (special (sRow 2 k)) = true := by
  decide +kernel

private theorem sRow3 : ∀ k, correct (special (sRow 3 k)) = true := by
  decide +kernel

private theorem sRow4 : ∀ k, correct (special (sRow 4 k)) = true := by
  decide +kernel

private theorem sRow5 : ∀ k, correct (special (sRow 5 k)) = true := by
  decide +kernel

private theorem sRow6 : ∀ k, correct (special (sRow 6 k)) = true := by
  decide +kernel

private theorem sRow7 : ∀ k, correct (special (sRow 7 k)) = true := by
  decide +kernel

private theorem sRow8 : ∀ k, correct (special (sRow 8 k)) = true := by
  decide +kernel

theorem check_special : ∀ n, correct (special n) = true := by
  intro x
  let r : Fin 9 := ⟨x.val / 81, by omega⟩
  let d : Fin 81 := ⟨x.val % 81, by omega⟩
  have eq : x = sRow r d := by
    apply Fin.ext
    simp only [r,d,sRow]
    omega
  rw [eq]
  generalize r = a
  fin_cases a
  · exact sRow0 d
  · exact sRow1 d
  · exact sRow2 d
  · exact sRow3 d
  · exact sRow4 d
  · exact sRow5 d
  · exact sRow6 d
  · exact sRow7 d
  · exact sRow8 d

theorem checked {m} (h : allowed m) : correct m = true := by
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact check_normal n
  exact check_special n

end WildExchange.Prisms
