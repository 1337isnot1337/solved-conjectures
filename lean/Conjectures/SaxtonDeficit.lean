import Conjectures.SaxtonSplit
import Conjectures.SaxtonPermanent

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

/-- Discard a proper subsystem so that the remaining rows are regular
after freezing the coordinates met by that subsystem. -/
theorem regular_remainder (hc : hits c D R = D) (hn : 2 * R.card ≤ D.card + 1)
    (hr : R.Nonempty) :
    ∃ S ⊂ R, regular c (R \ S) (D \ hits c D S) := by
  by_cases h : regular c R D
  · exact ⟨∅,empty_ssubset.mpr hr,by simpa [hits] using h⟩
  let f (S : Finset I) := 2 * S.card - (hits c D S).card
  obtain ⟨S,hs,hm⟩ := R.powerset.exists_max_image f ⟨R,mem_powerset_self _⟩
  have hS := mem_powerset.mp hs
  have hg : 1 < f S := by
    by_contra! he
    apply h
    intro T ht _
    have hq := (hm T (mem_powerset.mpr ht)).trans he
    unfold f at hq
    omega
  have hne : S ≠ R := by
    rintro rfl
    simp only [f,hc] at hg
    omega
  refine ⟨S,Finset.ssubset_iff_subset_ne.mpr ⟨hS,hne⟩,?_⟩
  intro T ht _
  have hT := ht.trans sdiff_subset
  have hd : Disjoint S T := disjoint_sdiff_self_right.mono_right ht
  have hq := hm (S ∪ T) (mem_powerset.mpr (union_subset hS hT))
  unfold f at hq hg
  rw [card_union_of_disjoint hd,split_support] at hq
  have := card_union_le (hits c D S) (hits c (D \ hits c D S) T)
  omega
end
end Saxton
