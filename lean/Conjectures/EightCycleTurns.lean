import Conjectures.EightCycleClique

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

def many (T : Finset (C × C)) (R : ℕ) :=
  ∀ H : Finset C, H.card ≤ R+1 → ∃ v ∈ T, v.1 ∉ H ∧ v.2 ∉ H ∧ v.1 ≠ v.2

def arm (T : Finset (C × C)) (i : C) := ∃ j, (i,j) ∈ T

variable {T : Finset (C × C)} {i : C}

theorem many.other (hm : many T R) (H : Finset C) (hc : H.card ≤ R) (i : C) :
    ∃ j h, (j,h) ∈ T ∧ i ≠ j ∧ j ∉ H ∧ h ∉ H ∧ j ≠ h := by
  obtain ⟨⟨j,h⟩,ht,hj,hh,hne⟩ :=
    hm (insert i H) ((card_insert_le i H).trans (Nat.succ_le_succ hc))
  simp only [mem_insert,not_or] at hj hh
  exact ⟨j,h,ht,Ne.symm hj.1,hj.2,hh.2,hne⟩

theorem many.two (hm : many T R) : ∃ i j, arm T i ∧ arm T j ∧ i ≠ j := by
  obtain ⟨v,hv,_⟩ := hm ∅ (by simp)
  obtain ⟨j,k,hjk,hne,_⟩ := hm.other ∅ (by simp) v.1
  exact ⟨v.1,j,⟨v.2,hv⟩,⟨k,hjk⟩,hne⟩

theorem few_turns [Fintype C] (ht : ∀ e ∈ T, e.1 ≠ e.2) (hm : ¬ many T R) :
    T.card ≤ 2 * (R+1) * Fintype.card C := by
  unfold many at hm
  push Not at hm
  obtain ⟨H,hH,h⟩ := hm
  have hc : T ⊆ (H ×ˢ univ) ∪ (univ ×ˢ H) := by
    intro e he
    by_cases h₁ : e.1 ∈ H
    · exact mem_union_left _ (mem_product.mpr ⟨h₁,mem_univ _⟩)
    have h₂ : e.2 ∈ H := by
      by_contra h₂
      exact ht _ he (h e he h₁ h₂)
    exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,h₂⟩)
  apply ((card_le_card hc).trans (card_union_le _ _)).trans
  rw [card_product,card_product,card_univ,mul_comm (Fintype.card C),← two_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hH)

end
end EightCycle.Shifts
