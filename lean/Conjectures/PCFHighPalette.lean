import Conjectures.PCFCompleteExtension

/-! If at most two colored vertices fail to be singletons, the palette
uses at most one more color than the number of singleton vertices. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C] {S : Finset V}
  {f : V → Option C} {x : V}

lemma repeated : x ∈ nonsingles f S ↔
    x ∈ S ∧ f x ≠ none ∧ ∃ y ∈ S, f y = f x ∧ y ≠ x := by
  rw [nonsingles, mem_sdiff,mem_union,holes,mem_filter,single_mem]
  by_cases a : x ∈ S <;> by_cases b : f x = none <;> simp [a,b]

theorem small_palette (h : (nonsingles f S).card ≤ 2) :
    (palette f S).card ≤ (singles f S).card + 1 := by
  have tiny : ((nonsingles f S).image f).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    by_contra ne
    obtain ⟨is,col,k,ks,eq,nk⟩ := repeated.mp hi
    have hk : k ∈ nonsingles f S :=
      repeated.mpr ⟨ks,by rwa [eq],i,is,eq.symm,nk.symm⟩
    have ij : i ≠ j := fun e => ne (congrArg f e)
    have kj : k ≠ j := fun e => ne (eq.symm.trans (congrArg f e))
    have sub : ({i,j,k} : Finset V) ⊆ nonsingles f S := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    have le := (card_le_card sub).trans h
    rw [card_insert_of_notMem (by simp [ij,nk.symm]),card_pair kj.symm] at le
    omega
  have sub : palette f S ⊆ (singles f S).image f ∪ (nonsingles f S).image f := by
    intro a ha
    obtain ⟨col,used⟩ := mem_erase.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp used
    by_cases hs : i ∈ singles f S
    · exact mem_union_left _ (mem_image_of_mem _ hs)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
      ⟨hi,by simp [holes,col,hs]⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le tiny))

/-- A constraint on a single set can be preserved by forbidding at most
`h` colors on each new member. -/
def Protects (f : V → Option C) (S : Finset V) (h : ℕ) (P : (V → Option C) → Prop) :=
  ∃ D : Finset (Option C), D.card ≤ h ∧
    ∀ x c, f x = none → (x ∈ S → some c ∉ D) → P (addColor f x c)

lemma protect_singletons {h : ℕ} (enough : h ≤ (singles f S).card) :
    Protects f S h (fun g => h ≤ (singles g S).card) := by
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq enough
  refine ⟨U.image f,card_image_le.trans_eq size,?_⟩
  intro v c hv safe
  rw [← size]
  apply card_le_card
  intro i hi
  exact single_survives hv (sub hi) (fun a b => safe a (mem_image.mpr ⟨i,hi,b.symm⟩))

end PCF
