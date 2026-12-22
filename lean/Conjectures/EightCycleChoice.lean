import Conjectures.EightCycleMatching

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

variable [Fintype C] [Fintype X] [DecidableEq C] [Nonempty X]

theorem collision (h : 2 * (Fintype.card C)^2 ≤ Fintype.card X) :
    2 * #(event fun f : C → X => ¬Injective f) ≤ Fintype.card (C → X) := by
  have ht : Fintype.card X * #(event fun f : C → X => ¬Injective f) ≤
      (univ : Finset (C × C)).card * Fintype.card (C → X) := by
    refine union_bound univ repeats ?_ (fun a _ => repeat_bound a)
    intro f hf
    obtain ⟨x,y,he,hne⟩ := not_injective_iff.mp hf
    exact ⟨(x,y),mem_univ _,hne,he⟩
  rw [card_univ,Fintype.card_prod,← sq] at ht
  apply le_of_mul_le_mul_left _ (Fintype.card_pos (α:=X))
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left 2 ht).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h

def failure (m : ℕ) (E : X × X → Prop) (f : C → X) :=
  ∃ S : Finset (C × C), S.card = m ∧ Matching S ∧ constraints E S f

theorem rare {E : X × X → Prop} (he : p * #(event E) ≤ 2 * (Fintype.card X)^2) :
    p^m * #(event (failure (C:=C) m E)) ≤
    ((Fintype.card C)^2)^m * (2^m * Fintype.card (C → X)) := by
  let A := ((univ : Finset (C × C)).powersetCard m).filter Matching
  have ha : A.card ≤ ((Fintype.card C)^2)^m := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard,card_univ,Fintype.card_prod,← sq]
    exact Nat.choose_le_pow _ _
  refine le_trans ?_ (Nat.mul_le_mul_right _ ha)
  refine union_bound A (constraints E) ?_ ?_
  · rintro f ⟨S,hs,hm,hf⟩
    exact ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hm⟩,hf⟩
  · intro S hs
    obtain ⟨hc,hm⟩ := mem_filter.mp hs
    rw [← (mem_powersetCard.mp hc).2]
    exact matching_bound he hm

theorem assign [Fintype M] [Zero M] (E : M → X × X → Prop)
    (he : ∀ z ≠ 0, p * #(event (E z)) ≤ 2 * (Fintype.card X)^2)
    (hc : 2 * (Fintype.card C)^2 ≤ Fintype.card X)
    (hm : 2 * Fintype.card M * ((Fintype.card C)^2)^m * 2^m < p^m) :
    ∃ f : C → X, Injective f ∧ ∀ z ≠ 0, ¬failure m (E z) f := by
  let A := (univ : Finset M).filter (· ≠ 0)
  let P := fun f : C → X => ∃ z ≠ 0, failure m (E z) f
  have ht : p^m * #(event P) ≤
      A.card * (((Fintype.card C)^2)^m * (2^m * Fintype.card (C → X))) := by
    refine union_bound A (fun z => failure m (E z)) ?_ ?_
    · rintro f ⟨z,hz,hf⟩
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,hf⟩
    · exact fun z hz => rare (he z (mem_filter.mp hz).2)
  have hp : 2 * #(event P) < Fintype.card (C → X) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^m))
    rw [mul_left_comm]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 ht)
    simp only [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (card_le_univ A)))).trans_lt hm) Fintype.card_pos
  obtain ⟨f,hf,h⟩ := avoid (collision hc) hp
  exact ⟨f,not_not.mp hf,fun z hz hfail => h ⟨z,hz,hfail⟩⟩

end
end EightCycle.Shifts
