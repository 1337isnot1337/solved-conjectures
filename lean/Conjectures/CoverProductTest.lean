import Conjectures.CoverProductMeasured
import Conjectures.CoverProductMakeFragments

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- The equality test needs only containment and disjointness. -/
def Passes (V : Finset α) (E : Finset (Finset α)) (r j : ℕ) : Prop :=
  Dense V E (V.card+1-j) ∧
    ¬ ∃ M, Fragments E M ∧ saving M = V.card+1-allowance V.card r j

theorem extremal_test (g : Parameters V E r k t) (hr : 3 ≤ r) (hv : r ≤ V.card) :
    k*t = maximum V.card r ↔ ∃ j, Retained V.card r j ∧ Passes V E r j := by
  have h := maximum_product g hr hv
  constructor
  · intro he
    obtain ⟨hk,ht⟩ := h.2.mp he
    have hl := (key_iff hr).mp hk.1
    refine ⟨k,hk,g.1.density g.2.1 (by omega),?_⟩
    have hp := allowance_pos hr hv hk.1
    rw [forbidden_iff g.1 hp]
    intro hc
    have := g.2.2.2 _ hc
    omega
  rintro ⟨j,hj,hd,ho⟩
  have hl := (key_iff hr).mp hj.1
  obtain ⟨T,hs,hT,hk⟩ := g.2.1.1
  have hu := dense_hit hd hs hT
  have ht : allowance V.card r j ≤ t := by
    by_contra! ht
    exact ho ((forbidden_iff g.1 (by omega : 1 ≤ allowance V.card r j)).mpr
      (g.2.2.1.weaken Subset.rfl (by omega)))
  refine h.1.antisymm ?_
  rw [← hj.2]
  exact Nat.mul_le_mul (by omega) ht

end
end CoverProduct
