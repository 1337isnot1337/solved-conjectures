import WildSwitchCheck
import WildExchangeSharp
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Winning repairs from the same centre
-/

namespace WildExchange.Bundle
open Finset WildFour

variable {D : Type*} [Fintype D] (B : Factorization Vertex D)

/-- Each index is an actual pair of exchanges by two_exchanges.
Distinct indices yield distinct (unlabelled) triple partitions by
distinct_partitions. -/
theorem successful (uses : twoFrom Example.palette B) (nc : Fintype.card D = 33) :
    ∃ U : Finset Index, 5 ≤ U.card ∧ ∀ i ∈ U, bad B (layout i) = ∅ := by
  refine enough weight price rebate B layout Example.palette uses all_pairs 10870 4
    weights.2 ?_
  rw [budget,weights.1,nc,rebate]
  decide

theorem switched (uses : twoFrom Example.palette B) (nc : Fintype.card D = 33) :
    HasWildNumber B.colour 22 ∧
    HasWildNumber (fun x y : Fin 33 => B.colour x.castSucc y.castSucc) 22 := by
  obtain ⟨U,size,won⟩ := successful B uses nc
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide) size)
  let e := (finSuccEquiv' (Fin.last 33)).symm
  have root : layout i none = e none := by
    rw [layout,change_root,change_root,fixed_root]
    rfl
  have eq (x : Fin 33) : e (some x) = x.castSucc := by
    unfold e
    rw [finSuccEquiv'_symm_some,Fin.succAbove_last_apply]
  simpa only [eq] using sharp_both B e (Fintype.card_fin _) nc _ root (won _ hi)

end WildExchange.Bundle
