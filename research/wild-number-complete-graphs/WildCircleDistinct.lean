import WildCircleWin
import Mathlib.Tactic.FinCases

/-!
# Distinguishing the 330 partitions

At each row, read off the pair of points that remain together.
Even this information suffices to recover the action.
-/

namespace WildExchange.Cyclic
open Finset WildFour

private def digitAt (P : Line) (i : Block) :=
  let z := name P (some (i,0))
  if z = name P (some (i,1)) then 2 else if z = name P (some (i,2)) then 1 else 0

private def record (P : Line) : ℕ :=
  (List.finRange 11).foldr (fun i z => digitAt P i + 3*z) 0

set_option maxHeartbeats 12000000 in
private theorem unique : ∀ g h : Action,
    record (base.trans (relabel g)) = record (base.trans (relabel h)) → g = h := by
  rintro ⟨u,v⟩
  fin_cases u <;> revert v <;> decide +kernel

/-- Membership of pairs in common blocks determines the parameter. -/
theorem distinct {g h : Action}
    (same : ∀ x y, name (base.trans (relabel g)) x = name (base.trans (relabel g)) y ↔
      name (base.trans (relabel h)) x = name (base.trans (relabel h)) y) : g = h := by
  apply unique
  simp only [record,digitAt,same]

theorem many {C : Type*} [Fintype C] (F : Factorization Point C)
    (nc : Fintype.card C = 33) (ok : fits F) :
    ∃ S : Finset Action, 132 ≤ S.card ∧
      (∀ g ∈ S, (base.trans (relabel g)) none = none ∧ bad F (base.trans (relabel g)) = ∅) ∧
      (∀ g ∈ S, ∀ h ∈ S, (∀ x y,
        name (base.trans (relabel g)) x = name (base.trans (relabel g)) y ↔
        name (base.trans (relabel h)) x = name (base.trans (relabel h)) y) → g = h) :=
  ⟨good F,good_count F nc ok,fun _ hg => good_layout F hg,fun _ _ _ _ e => distinct e⟩

end WildExchange.Cyclic
