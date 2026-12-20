import Conjectures.PCFDefs

namespace PCF
open Finset
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C] {f g : V → Option C} {S X : Finset V}

theorem singles_inj (f : V → Option C) (S : Finset V) :
    Set.InjOn f ↑(singles f S) := by
  intro i hi j hj e
  exact (mem_filter.mp hj).2.2 i (mem_filter.mp hi).1 e

theorem singles_loss (h : ∀ i ∈ S, i ∉ X → f i = g i) :
    (singles f S).card ≤ (singles g S).card + 2*X.card := by
  let U := singles f S \ (singles g S ∪ X)
  have sub : U.image f ⊆ X.image g := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨fi,ni⟩ := mem_sdiff.mp hi
    obtain ⟨si,ne,un⟩ := mem_filter.mp fi
    have e := h i si (fun m => ni (mem_union_right _ m))
    by_contra hn
    apply ni
    apply mem_union_left
    refine mem_filter.mpr ⟨si,e ▸ ne,fun j sj eq => ?_⟩
    have a := eq.trans e.symm
    have nj : j ∉ X := fun m => hn (mem_image.mpr ⟨j,m,a⟩)
    exact un _ sj ((h j sj nj).trans a)
  have hU : U.card ≤ X.card := by
    have inj : Set.InjOn f ↑U := (singles_inj f S).mono (show ↑U ⊆ (singles f S : Set V)
      from fun _ hi => (mem_sdiff.mp hi).1)
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub).trans card_image_le
  have he : singles f S ⊆ U ∪ (singles g S ∪ X) := by
    intro i hi
    by_cases a : i ∈ singles g S ∪ X
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,a⟩)
  have e := (card_le_card he).trans (card_union_le _ _)
  have o := card_union_le (singles g S) X
  omega

end
end PCF
