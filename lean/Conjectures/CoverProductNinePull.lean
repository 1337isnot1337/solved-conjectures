import Conjectures.CoverProductNineLabels

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

open Nine

theorem Blocks.normalized (g : Blocks V M 3 1) (hv : V.card = 9) :
    ∃ N, Form N := by
  obtain ⟨k,hk,hl,hr⟩ := g.label hv
  have he : (univ.image k).card = (univ : Block).card := by
    rw [hk,hv,card_univ];decide
  have hf : Function.Injective k :=
    fun _ _ h => card_image_iff.mp he (mem_univ _) (mem_univ _) h
  have hu : ∀ x, k x ∈ V := fun x => hk ▸ mem_image_of_mem _ (mem_univ x)
  have ht : ∀ x ∈ V, ∃ a, k a = x := by
    intro x hx
    rw [← hk] at hx
    obtain ⟨a,_,ha⟩ := mem_image.mp hx
    exact ⟨a,ha⟩
  refine ⟨fun T => T.image k ∈ M,hl,hr,?_,?_,?_⟩
  · intro T hT
    have hs : T.image k ⊆ V := hk ▸ image_mono k (subset_univ T)
    obtain ⟨x,hx,ho,hm⟩ := g.pick hs (by rw [card_image_of_injective _ hf,hT])
    obtain ⟨a,rfl⟩ := ht x hx
    refine ⟨a,fun ha => ho (mem_image_of_mem _ ha),?_⟩
    rwa [image_insert]
  · intro A B ha hb
    have h := g.meet ha hb
    rw [← image_inter _ _ hf] at h
    exact image_nonempty.mp h
  · obtain ⟨B,hb,ho⟩ := g.omitOne (hu 0)
    let U := univ.filter (fun a => k a ∈ B)
    have hB : U.image k = B := by
      ext x
      refine ⟨fun hx => ?_,fun hx => ?_⟩
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp ha).2
      obtain ⟨a,rfl⟩ := ht x (g.inside hb hx)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
    refine ⟨U,?_,?_,fun h => ho (mem_filter.mp h).2⟩
    · rwa [hB]
    rw [← card_image_of_injective _ hf,hB,g.size hb]

end
end CoverProduct
