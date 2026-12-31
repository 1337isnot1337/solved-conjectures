import WildCircleData
import WildExchangeSharp

/-!
# Sharpness for mixtures of row and layer reflections

Each colour excludes at most six of the 330 parameter choices.
For a regular colour it excludes none.
-/

namespace WildExchange.Cyclic
open Finset WildFour

variable {C : Type*} [Fintype C] (F : Factorization Point C)

def fits : Prop := ∀ c, allowed (F.mate c)

noncomputable def good : Finset Action := univ \ univ.biUnion (lost F)

theorem good_count (nc : Fintype.card C = 33) (ok : fits F) :
    132 ≤ (good F).card := by
  have h : (univ.biUnion (lost F)).card ≤ 198 := calc
    _ ≤ ∑ c, (lost F c).card := card_biUnion_le
    _ ≤ ∑ _c : C, 6 := sum_le_sum fun c _ => lost_le F c (ok c)
    _ = 198 := by simp [nc]
  have total : (univ : Finset Action).card = 330 := by simp [Action,Block,Layer]
  have eq := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion (lost F)))
  unfold good
  omega

theorem good_layout {g : Action} (hg : g ∈ good F) :
    (base.trans (relabel g)) none = none ∧ bad F (base.trans (relabel g)) = ∅ := by
  refine ⟨?_,eq_empty_of_forall_notMem ?_⟩
  · rw [Equiv.trans_apply,form.1,relabel_none]
  intro c hc
  exact (mem_sdiff.mp hg).2
    (mem_biUnion.mpr ⟨c,mem_univ _,(mem_lost F c g).mpr ((mem_bad _ _ _).mp hc)⟩)

/-- The label none is prescribed. Both the full graph and its
restriction to the ordinary points have wild number 22. -/
theorem sharp (nc : Fintype.card C = 33) (ok : fits F) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22 := by
  obtain ⟨g,hg⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (good_count F nc ok))
  obtain ⟨root,won⟩ := good_layout F hg
  exact sharp_both (U := Port) F (Equiv.refl Point) (by simp [Port,Block]) nc _ root won

end WildExchange.Cyclic
