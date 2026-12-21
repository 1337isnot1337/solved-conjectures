import Conjectures.CoverProductBlocks
import Conjectures.CoverProductColour

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def Paint (M : Finset (Finset α)) (T U : Finset α) (d : ℕ) (X : Finset α) (x : α) :=
  X ⊆ U ∧ X.card = d ∧ x ∈ T ∧ insert x X ∈ M

theorem Blocks.meet (g : Blocks V M d 1) (ha : A ∈ M) (hb : B ∈ M) :
    (A ∩ B).Nonempty := card_pos.mp (g.pair ha hb)

theorem Blocks.hits (g : Blocks V M d 1) (ha : A ∈ M) : Hits M A := by
  intro B hb
  obtain ⟨x,hx⟩ := g.meet hb ha
  exact ⟨x,mem_inter.mp hx⟩

theorem Blocks.paint (g : Blocks V M d 1) (ht : Hits M T)
    (hu : U ⊆ V \ T) (hx : X ⊆ U) (hc : X.card = d) :
    ∃ a, Paint M T U d X a := by
  obtain ⟨B,hb,hs⟩ := g.extend _ ((hx.trans hu).trans sdiff_subset) hc
  obtain ⟨a,ha,h⟩ := ht hb
  have hax : a ∉ X := fun h' => (mem_sdiff.mp (hu (hx h'))).2 h
  have he := eq_of_subset_of_card_le (insert_subset ha hs)
    (by rw [g.size hb,card_insert_of_notMem hax,hc])
  exact ⟨a,hx,hc,h,by rwa [he]⟩

theorem Blocks.rigid (g : Blocks V M d 1) (hu : U ⊆ V \ T) :
    Rigidity (Paint M T U d) := by
  rintro X Y a b ⟨hx,_,ha,h1⟩ ⟨hy,_,hb,h2⟩ hd
  obtain ⟨x,hx'⟩ := g.meet h1 h2
  have h : x ∈ X → x ∉ Y := fun he => disjoint_left.mp hd he
  grind

theorem Blocks.exists_block (g : Blocks V M d 1) : ∃ B, B ∈ M := by
  have hn := g.count
  obtain ⟨X,hx,hd⟩ := exists_subset_card_eq (show d ≤ V.card by omega)
  obtain ⟨B,hb,_⟩ := g.extend _ hx hd
  exact ⟨B,hb⟩

/-- Above the disjointness threshold every outside d-set has the same
colour. A block avoiding that colour cannot meet all such sets. -/
theorem Blocks.ceiling (g : Blocks V M d 1) : V.card ≤ 3*d+1 := by
  obtain ⟨B,hb⟩ := g.exists_block
  have hh := card_sdiff_add_card_eq_card (g.inside hb)
  rw [g.size hb] at hh
  by_contra! h
  obtain ⟨X,hx,hd⟩ := exists_subset_card_eq (show d ≤ (V \ B).card by omega)
  have ht := g.hits hb
  obtain ⟨a,ha⟩ := g.paint ht (Subset.refl _) hx hd
  obtain ⟨C,hc,ho⟩ := g.omitOne (g.inside hb ha.2.2.1)
  obtain ⟨b,hb',hb''⟩ := ht hc
  have hn := card_sdiff_add_card_inter (V \ B) C
  have hl : (V \ B) ∩ C ⊆ C.erase b := by grind
  have hv := card_le_card hl
  rw [card_erase_of_mem hb',g.size hc] at hv
  obtain ⟨Y,hy,hY⟩ := exists_subset_card_eq (show d ≤ ((V \ B) \ C).card by omega)
  obtain ⟨z,hz⟩ := g.paint ht (Subset.refl _) (hy.trans sdiff_subset) hY
  have hne : a ≠ z := by
    intro he
    obtain ⟨w,hw⟩ := g.meet hc hz.2.2.2
    grind
  have hh' : Lists (V \ B) d (Paint M B (V \ B) d) :=
    ⟨fun _ _ hp => ⟨hp.1,hp.2.1⟩,fun _ => g.paint ht (Subset.refl _),X,Y,a,z,ha,hz,hne⟩
  have := hh'.tight (g.rigid (Subset.refl _))
  omega

end
end CoverProduct
