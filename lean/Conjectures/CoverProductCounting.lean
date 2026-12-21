import Conjectures.CoverProductCore

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
variable {β : Type*} [DecidableEq β] {f : α → Finset β} {T : Finset β}

omit [DecidableEq α] in
theorem tiled (hs : ∀ a ∈ A, f a ⊆ T) (hc : ∀ a ∈ A, (f a).card = n)
    (ht : ∀ x ∈ T, ∃! a, a ∈ A ∧ x ∈ f a) : T.card = A.card*n := by
  have he : T = A.biUnion f := by
    ext x
    rw [mem_biUnion]
    refine ⟨fun hx => ?_,fun ⟨a,ha,hh⟩ => hs a ha hh⟩
    obtain ⟨a,⟨ha,hx⟩,_⟩ := ht _ hx
    exact ⟨a,ha,hx⟩
  have hd : (A : Set α).PairwiseDisjoint f := by
    intro a ha b hb hn
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact hn ((ht _ (hs _ ha hx)).unique ⟨ha,hx⟩ ⟨hb,hy⟩)
  rw [he,card_biUnion hd,sum_congr (s₂:=A) rfl hc,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem split_size (A B C : Finset α) :
    (A ∩ B).card ≤ (A \ C).card + (C ∩ B).card :=
  (card_le_card (show A ∩ B ⊆ (A \ C) ∪ (C ∩ B) by grind)).trans (card_union_le _ _)

theorem step_distance (X Y Z : Finset α) :
    (X \ Z).card ≤ (X \ Y).card + (Y \ Z).card :=
  (card_le_card (show X \ Z ⊆ (X \ Y) ∪ (Y \ Z) by grind)).trans (card_union_le _ _)

theorem one_off (ha : A.card = B.card) (hd : (A \ B).card ≤ 1) (hne : A ≠ B) :
    ∃ a ∈ A, a ∉ B ∧ ∃ b ∈ B, b ∉ A ∧ B = insert b (A.erase a) := by
  have h0 : ¬ A ⊆ B := fun h => hne (eq_of_subset_of_card_le h ha.ge)
  obtain ⟨a,hx,hy⟩ := not_subset.mp h0
  have hh := card_pos.mpr (show (A \ B).Nonempty from ⟨a,mem_sdiff.mpr ⟨hx,hy⟩⟩)
  have hc := card_sdiff_comm ha
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
  have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr
    (mem_sdiff.mpr ⟨hx,hy⟩)) (by rw [card_singleton];omega)
  have ht : b ∈ B \ A := by rw [hb];simp
  obtain ⟨hb',hb''⟩ := mem_sdiff.mp ht
  refine ⟨a,hx,hy,b,hb',hb'',?_⟩
  ext x
  have h1 : x ∈ B \ A ↔ x = b := by rw [hb];simp
  have h2 : x ∈ A \ B ↔ x = a := by rw [← he];simp
  grind

end
end CoverProduct
