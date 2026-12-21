import Conjectures.CoverProductBlocks
import Conjectures.CoverProductExchange

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Blocks.opposite (g : Blocks V M d h) (hb : B ∈ M) (hs : X ⊆ V)
    (hc : X.card = d) (hd : Disjoint B X) :
    ∃ C ∈ M, (B ∩ C).card = h ∧ C ⊆ B ∪ X := by
  obtain ⟨C,hC,hx⟩ := g.extend _ hs hc
  have hl := g.pair hb hC
  have he := card_sdiff_add_card_eq_card hx
  rw [g.size hC,hc] at he
  have hu : B ∩ C ⊆ C \ X := by
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2,disjoint_left.mp hd (mem_inter.mp hy).1⟩
  have heq := eq_of_subset_of_card_le hu (by omega)
  exact ⟨C,hC,by rw [heq];omega,by
    calc
      C = (C \ X) ∪ X := (sdiff_union_of_subset hx).symm
      _ ⊆ B ∪ X := by rw [← heq];exact union_subset_union inter_subset_left (Subset.refl _)⟩

def Pin (V : Finset α) (M : Finset (Finset α)) (H : Finset α) (h : ℕ) :=
  H ⊆ V ∧ H.card = h ∧ ∀ B ∈ M, h ≤ (H ∩ B).card + 1

theorem Blocks.pin (g : Blocks V M d h) : ∃ H, Pin V M H h := by
  have hn := g.count
  obtain ⟨X,hx,ht⟩ := exists_subset_card_eq (show d ≤ V.card by omega)
  obtain ⟨B,hb,_⟩ := g.extend _ hx ht
  obtain ⟨Y,hy,he,hd⟩ := disjoint_partner (g.inside hb) (by rw [g.size hb];omega : B.card+d ≤ V.card)
  obtain ⟨C,hc,hi,_⟩ := g.opposite hb hy he hd
  exact ⟨B ∩ C,inter_subset_left.trans (g.inside hb),hi,fun _ hf => g.triple hb hc hf⟩

theorem Pin.missing (p : Pin V M H h) (ha : a ∈ H) (hb : B ∈ M) (ho : a ∉ B) :
    H.erase a ⊆ B := by
  have h1 := p.2.2 _ hb
  have h2 := card_erase_add_one ha
  have h3 := p.2.1
  have he := eq_of_subset_of_card_le (show H ∩ B ⊆ H.erase a by grind) (by omega)
  rw [← he]
  exact inter_subset_right

structure Tip (M : Finset (Finset α)) (H : Finset α) (a y : α) : Prop where
  outside : y ∉ H
  paired : ∃ B ∈ M, ∃ C ∈ M, a ∉ B ∧ a ∉ C ∧ B ∩ C = insert y (H.erase a)

theorem Blocks.tip (g : Blocks V M d h) (p : Pin V M H h) (ha : a ∈ H) :
    ∃ y ∈ V, Tip M H a y := by
  obtain ⟨B,hb,ho⟩ := g.omitOne (p.1 ha)
  have hl := p.missing ha hb ho
  have hs := insert_subset (p.1 ha) (g.inside hb)
  have ht := g.count
  obtain ⟨X,hx,hc,hd⟩ := disjoint_partner hs (by rw [card_insert_of_notMem ho,g.size hb];omega :
    (insert a B).card + d ≤ V.card)
  obtain ⟨C,hC,hi,hx'⟩ := g.opposite hb hx hc (hd.mono_left (subset_insert _ _))
  have hax : a ∉ X := disjoint_left.mp hd (mem_insert_self _ _)
  have hao : a ∉ C := by grind
  have hk := p.missing ha hC hao
  have he := card_erase_add_one ha
  have hn := p.2.1
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card
    (show (H.erase a).card < (B ∩ C).card by omega)
  refine ⟨y,g.inside hb (mem_inter.mp hy).1,by grind,B,hb,C,hC,ho,hao,?_⟩
  exact (eq_of_subset_of_card_le (insert_subset hy (subset_inter hl hk))
    (by rw [card_insert_of_notMem hy'];omega)).symm

end
end CoverProduct
