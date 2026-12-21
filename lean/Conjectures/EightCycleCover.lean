import Conjectures.EightCycleChoice

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

variable [Fintype C] {E : X × X → Prop} {f : C → X}

omit [Fintype C] in
theorem Matching.more {a : C × C} {S : Finset (C × C)}
    (hs : Matching S) (hne : a.1 ≠ a.2) (hc : ∀ b ∈ S, ¬conflicts a b) :
    Matching (insert a S) := by
  constructor
  · simpa only [forall_mem_insert] using And.intro hne hs.1
  · intro b hb c hc' ht
    rcases mem_insert.mp hb with rfl|hbs
    · rcases mem_insert.mp hc' with rfl|hc'
      · rfl
      · exact (hc _ hc' ht).elim
    · rcases mem_insert.mp hc' with rfl|hc'
      · exact (hc _ hbs (by unfold conflicts at *;grind)).elim
      · exact hs.2 _ hbs _ hc' ht

theorem small_cover (hf : ¬failure m E f) :
    ∃ H : Finset C, H.card ≤ 2*m ∧
      ∀ i ∉ H, ∀ j ∉ H, i ≠ j → ¬E (f i,f j) := by
  let A := univ.filter (fun S : Finset (C × C) => S.card ≤ m ∧ Matching S ∧ constraints E S f)
  have ha : ∅ ∈ A := by simp [A,Matching,constraints]
  obtain ⟨S,hs,hmax⟩ := exists_max_image A card ⟨_,ha⟩
  obtain ⟨hsm,hmt,he⟩ := (mem_filter.mp hs).2
  have hlt : S.card < m := lt_of_le_of_ne hsm (fun h => hf ⟨S,h,hmt,he⟩)
  refine ⟨S.image Prod.fst ∪ S.image Prod.snd,?_,?_⟩
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hsm) (card_image_le.trans hsm))
  intro i hi j hj hn h
  have hc : ∀ b ∈ S, ¬conflicts (i,j) b := by
    intro b hb ht
    rcases ht with h'|h'|h'|h'
    · exact hi (mem_union_left _ (mem_image.mpr ⟨b,hb,h'.symm⟩))
    · exact hi (mem_union_right _ (mem_image.mpr ⟨b,hb,h'.symm⟩))
    · exact hj (mem_union_left _ (mem_image.mpr ⟨b,hb,h'.symm⟩))
    · exact hj (mem_union_right _ (mem_image.mpr ⟨b,hb,h'.symm⟩))
  have hn' : (i,j) ∉ S := fun hb => hc _ hb (Or.inl rfl)
  have hi' : insert (i,j) S ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,?_,hmt.more hn hc,?_⟩
    · rwa [card_insert_of_notMem hn']
    · unfold constraints
      rw [forall_mem_insert]
      exact ⟨h,he⟩
  have hu := hmax _ hi'
  rw [card_insert_of_notMem hn'] at hu
  omega

end
end EightCycle.Shifts
