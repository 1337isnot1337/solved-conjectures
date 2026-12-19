import Conjectures.CoverProductPalette

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
open scoped Classical

structure Minimal (M : Finset (Finset α)) (T : Finset α) : Prop where
  hits : Hits M T
  needed : ∀ a ∈ T, ¬ Hits M (T.erase a)

theorem Blocks.minimal (g : Blocks V M d 1) (hb : B ∈ M) :
    ∃ T ⊆ B, Minimal M T := by
  let S := B.powerset.filter (Hits M)
  have he : B ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),g.hits hb⟩
  obtain ⟨T,ht,hl⟩ := exists_min_image S Finset.card ⟨B,he⟩
  obtain ⟨hs,hu⟩ := mem_filter.mp ht
  have hh := mem_powerset.mp hs
  refine ⟨T,hh,hu,fun a ha h => ?_⟩
  have := hl (T.erase a) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset a T).trans hh),h⟩)
  have := card_erase_add_one ha
  omega

theorem Blocks.two (g : Blocks V M d 1) (ht : T ⊆ V) (hh : Hits M T) :
    2 ≤ T.card := by
  obtain ⟨B,hb⟩ := g.exists_block
  obtain ⟨a,_,ha⟩ := hh hb
  obtain ⟨C,hc,ho⟩ := g.omitOne (ht ha)
  obtain ⟨b,hb',hb⟩ := hh hc
  have h := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
  rw [card_insert_of_notMem (by grind),card_singleton] at h
  exact h

theorem Minimal.used (s : Minimal M T) (g : Blocks V M d 1) (ha : a ∈ T) :
    ∃ X, Paint M T (V \ T) d X a := by
  have h := s.needed a ha
  unfold Hits at h
  push Not at h
  obtain ⟨B,hb,ht⟩ := h
  obtain ⟨b,hb',hT⟩ := s.hits hb
  have hi := ht b hb'
  have hba : b = a := by grind
  subst b
  have hc := g.inside hb
  refine ⟨B.erase a,?_,by rw [card_erase_of_mem hb',g.size hb];omega,ha,
    by rwa [insert_erase hb']⟩
  intro x hx
  have he := ht x (mem_erase.mp hx).2
  grind

theorem Minimal.lists (s : Minimal M T) (g : Blocks V M d 1) (ht : T ⊆ V) :
    Lists (V \ T) d (Paint M T (V \ T) d) := by
  have h := g.two ht s.hits
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b,hb,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset α).card < T.card by rw [card_singleton];omega)
  obtain ⟨X,hx⟩ := s.used g ha
  obtain ⟨Y,hy⟩ := s.used g hb
  exact ⟨fun _ _ hp => ⟨hp.1,hp.2.1⟩,fun _ => g.paint s.hits (Subset.refl _),
    X,Y,a,b,hx,hy,by grind⟩

end
end CoverProduct
