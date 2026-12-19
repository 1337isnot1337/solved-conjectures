import Conjectures.CoverProductBad

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
/-- A complement family in the first quotient. -/
structure Blocks (V : Finset α) (M : Finset (Finset α)) (d h : ℕ) : Prop where
  count : 2*d+h+1 ≤ V.card
  inside : ∀ ⦃B⦄, B ∈ M → B ⊆ V
  size : ∀ ⦃B⦄, B ∈ M → B.card = d+h
  extend : ∀ X ⊆ V, X.card = d → ∃ B ∈ M, X ⊆ B
  omitOne : ∀ ⦃x⦄, x ∈ V → ∃ B ∈ M, x ∉ B
  pair : ∀ ⦃B C⦄, B ∈ M → C ∈ M → h ≤ (B ∩ C).card
  triple : ∀ ⦃B C D⦄, B ∈ M → C ∈ M → D ∈ M → h ≤ (B ∩ C ∩ D).card + 1
  common : ∀ N ⊆ M, N.card ≤ h+1 → ∃ x ∈ V, ∀ B ∈ N, x ∈ B

def complements (V : Finset α) (E : Finset (Finset α)) :=
  E.image (fun e => V \ e)

theorem System.compl_mem (g : System V E r) :
    B ∈ complements V E ↔ B ⊆ V ∧ V \ B ∈ E := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hs := g.inside he
    exact ⟨sdiff_subset,by rwa [show V \ (V \ e) = e by ext;grind]⟩
  rintro ⟨hs,he⟩
  exact mem_image.mpr ⟨V \ B,he,by ext;grind⟩

theorem Bad.common (g : Bad V E r 1 d h) (hs : N ⊆ complements V E)
    (hc : N.card ≤ h+1) : ∃ x ∈ V, ∀ B ∈ N, x ∈ B := by
  by_contra! hn
  apply g.high
  refine ⟨complements V N,?_,card_image_le.trans (by omega : N.card ≤ 1+h),fun x hx => ?_⟩
  · intro e he
    obtain ⟨B,hb,rfl⟩ := mem_image.mp he
    exact (g.sys.compl_mem.mp (hs hb)).2
  obtain ⟨B,hb,hu⟩ := hn x hx
  exact mem_all.mpr ⟨V \ B,mem_image_of_mem _ hb,mem_sdiff.mpr ⟨hx,hu⟩⟩

theorem Bad.blocks (g : Bad V E r 1 d h) : Blocks V (complements V E) d h := by
  have hv := g.order
  rw [one_mul] at hv
  have hi := g.small
  have hs : ∀ ⦃B⦄, B ∈ complements V E → B ⊆ V := fun _ h => (g.sys.compl_mem.mp h).1
  have hc : ∀ ⦃B⦄, B ∈ complements V E → Covers (V \ B) E 1 :=
    fun _ h => single (g.sys.compl_mem.mp h).2 (Subset.refl _)
  refine ⟨by omega,hs,?_,?_,?_,?_,?_,fun _ => g.common⟩
  · intro B hb
    have hn := g.sys.uniform (g.sys.compl_mem.mp hb).2
    have := card_sdiff_add_card_eq_card (hs hb)
    omega
  · intro X hx ht
    have := card_sdiff_add_card_eq_card hx
    obtain ⟨e,he,hu⟩ := g.dense (V \ X) sdiff_subset (by omega)
    exact ⟨V \ e,mem_image_of_mem _ he,by grind⟩
  · intro x hx
    obtain ⟨e,he,hu⟩ := g.sys.through hx
    exact ⟨V \ e,mem_image_of_mem _ he,by grind⟩
  · intro B C hb hC
    have hn := g.uncovered ((hc hb).add (hc hC))
    have := card_le_card (show V \ ((V \ B) ∪ (V \ C)) ⊆ B ∩ C by grind)
    omega
  intro B C D hb hC hD
  have hn := g.uncovered (((hc hb).add (hc hC)).add (hc hD))
  have := card_le_card (show V \ ((V \ B) ∪ (V \ C) ∪ (V \ D)) ⊆ B ∩ C ∩ D by grind)
  omega

end
end CoverProduct
