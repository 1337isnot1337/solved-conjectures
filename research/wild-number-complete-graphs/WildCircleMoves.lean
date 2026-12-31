import WildCircleMix
import Mathlib.Tactic.FinCases

/-!
# A centre and four single exchanges

Outcomes zero through three have the same circle. Outcome four
improves the count when every matching has two distinct row
parameters. Its table is used only on such parameters.
-/

namespace WildExchange.Cyclic
open Finset WildFour

def seat : Fin 5 → Move
  | 1 => ((4,1),(8,2))
  | 2 => ((8,1),(10,2))
  | 3 => ((3,2),(10,1))
  | _ => ((2,1),(8,0))

def centre := change base (seat 1)

def outcome (i : Fin 5) := if i = 0 then centre else change centre (seat i)

theorem resident : ∀ i, i ≠ 4 → circular (outcome i) := by decide +kernel

def holes : Fin 5 → Finset (Block × Block × Layer)
  | 0 => {(0,6,0),(6,8,0),(9,0,0),(1,7,0),(3,1,2),(6,1,2),(6,9,1),(9,0,1)}
  | 1 => {(0,6,0),(9,0,0),(1,7,0),(6,1,2),(7,5,2),(10,0,2)}
  | 2 => {(1,7,0),(3,8,2),(6,1,2),(9,1,2),(1,2,2),(4,6,2),(6,9,1)}
  | 3 => {(0,6,0),(3,1,0),(6,8,0),(1,7,0),(2,1,1),(3,1,2),(6,1,2),(3,1,1),(10,3,2)}
  | _ => {(9,6,0),(9,6,2),(3,9,1)}

set_option maxHeartbeats 8000000

private def tracked (i : Fin 5) : Prop :=
  ∀ a b z, a ≠ b → (mapTest (outcome i) (splitMate a b z) = true ↔ (a,b,z) ∈ holes i)

private theorem checked0 : tracked 0 := by unfold tracked; decide +kernel
private theorem checked1 : tracked 1 := by unfold tracked; decide +kernel
private theorem checked2 : tracked 2 := by unfold tracked; decide +kernel
private theorem checked3 : tracked 3 := by unfold tracked; decide +kernel
private theorem checked4 : tracked 4 := by unfold tracked; decide +kernel

theorem missed_iff (i : Fin 5) : ∀ a b z, a ≠ b →
    (mapTest (outcome i) (splitMate a b z) = true ↔ (a,b,z) ∈ holes i) := by
  change tracked i
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4

def options (allSplit : Bool) : Finset (Fin 5) :=
  if allSplit then univ else univ.erase 4

theorem option_count (s : Bool) : (options s).card = if s then 5 else 4 := by
  cases s <;> decide +kernel

theorem losses (s : Bool) : ∑ i ∈ options s, (holes i).card = if s then 33 else 30 := by
  cases s <;> decide +kernel
end WildExchange.Cyclic
