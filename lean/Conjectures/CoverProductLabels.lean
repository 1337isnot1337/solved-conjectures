import Conjectures.CoverProductCap
import Conjectures.CoverProductSplit

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def Label (V I : Finset α) (M : Finset (Finset α)) (d : ℕ) (X : Finset α) (a : α) :=
  a ∈ I ∧ X ⊆ V \ I ∧ X.card = d ∧ I.erase a ∪ X ∈ M

variable (g₀ : Blocks V M d h) (p : Cap V M I h)
include g₀ p

theorem label_for (ha : a ∈ I) (hb : B ∈ M) (ho : a ∉ B) : Label V I M d (B \ I) a := by
  have hc := p.2.1
  have hl := p.2.2 _ hb
  have hh := card_erase_add_one ha
  have ht : I ∩ B = I.erase a := eq_of_subset_of_card_le (by grind) (by omega)
  have he := card_sdiff_add_card_inter B I
  rw [inter_comm,ht,g₀.size hb] at he
  have hi := g₀.inside hb
  refine ⟨ha,by grind,by omega,?_⟩
  rwa [← ht,show I ∩ B ∪ B \ I = B by ext;grind]

theorem label_each (ha : a ∈ I) : ∃ X, Label V I M d X a := by
  obtain ⟨B,hb,ho⟩ := g₀.omitOne (p.1 ha)
  exact ⟨_,label_for g₀ p ha hb ho⟩

theorem label_total (hs : X ⊆ V \ I) (hc : X.card = d) : ∃ a, Label V I M d X a := by
  obtain ⟨B,hb,hx⟩ := g₀.extend _ (hs.trans sdiff_subset) hc
  have hi := g₀.size hb
  have ht := p.2.1
  have he := card_sdiff_add_card_inter B I
  have hl := p.2.2 _ hb
  rw [inter_comm] at he
  have h : X = B \ I := eq_of_subset_of_card_le (by grind) (by omega)
  have hh := congrArg Finset.card h
  obtain ⟨a,ha,ho⟩ := exists_mem_notMem_of_card_lt_card (show (I ∩ B).card < I.card by omega)
  exact ⟨a,h.symm ▸ label_for g₀ p ha hb (by grind)⟩

theorem labels (hh : 1 ≤ h) : Lists (V \ I) d (Label V I M d) := by
  have ht := p.2.1
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < I.card)
  obtain ⟨b,hb,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset α).card < I.card by rw [card_singleton];omega)
  obtain ⟨X,hx⟩ := label_each g₀ p ha
  obtain ⟨Y,hy⟩ := label_each g₀ p hb
  exact ⟨fun _ _ hz => ⟨hz.2.1,hz.2.2.1⟩,fun _ => label_total g₀ p, X,Y,a,b,hx,hy,by grind⟩

theorem rigid_labels : Rigidity (Label V I M d) := by
  rintro X Y a b ⟨ha,hx,_,hu⟩ ⟨hb,hy,_,hv⟩ hd
  by_contra h
  have hh := card_erase_add_one (show b ∈ I.erase a by grind)
  have he := card_erase_add_one ha
  have hc := p.2.1
  have hl := g₀.pair hu hv
  have hs : (I.erase a ∪ X) ∩ (I.erase b ∪ Y) ⊆ (I.erase a).erase b := by
    intro z hz
    have hn : z ∈ X → z ∉ Y := fun h => disjoint_left.mp hd h
    grind
  have := card_le_card hs
  omega

end
end CoverProduct
