import Conjectures.CoverProductSpectrum

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Blocks.pick (g : Blocks V M d 1) (hs : X ⊆ V) (hc : X.card = d) :
    ∃ x ∈ V, x ∉ X ∧ insert x X ∈ M := by
  obtain ⟨B,hb,ht⟩ := g.extend _ hs hc
  have hn := g.size hb
  obtain ⟨y,hy,ho⟩ := exists_mem_notMem_of_card_lt_card (show X.card < B.card by omega)
  have he := eq_of_subset_of_card_le (insert_subset hy ht)
    (by rw [card_insert_of_notMem ho];omega)
  exact ⟨y,g.inside hb hy,ho,he.symm ▸ hb⟩

theorem Blocks.touch (g : Blocks V M d 1) (he : insert z F ∈ M)
    (hf : Disjoint F B) (hb : B ∈ M) : z ∈ B := by
  obtain ⟨x,hx⟩ := g.meet he hb
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  rcases mem_insert.mp hx with h | h
  · exact h ▸ hy
  exact (disjoint_left.mp hf h hy).elim

theorem Blocks.outside (g : Blocks V M d 1) (hc : X.card + d ≤ V.card)
    (hs : X ⊆ V) : ∃ z ∈ V, ∀ B ∈ M, B ⊆ X → z ∈ B := by
  obtain ⟨F,hf,ht,hd⟩ := disjoint_partner hs hc
  obtain ⟨z,hz,_,he⟩ := g.pick hf ht
  exact ⟨z,hz,fun _ hb hs => g.touch he (hd.symm.mono_right hs) hb⟩

theorem Blocks.missed (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card) (ht : T ⊆ V)
    (hj : J ⊆ V \ T) (hc : J.card = d+2) (ha : a ∈ tones M T d J)
    (hb : b ∈ tones M T d J) (hne : a ≠ b) :
    ∃ z ∈ J, a ∉ tones M T d (J.erase z) ∧ b ∉ tones M T d (J.erase z) := by
  have ha' := tones_sub ha
  have hb' := tones_sub hb
  have h1 := card_insert_le a (insert b J)
  have h2 := card_insert_le b J
  have hs := insert_subset (ht ha') (insert_subset (ht hb') (hj.trans sdiff_subset))
  obtain ⟨z,_,hh⟩ := g.outside (by omega) hs
  obtain ⟨X,hx,_,_,hX⟩ := tone_mem.mp ha
  obtain ⟨Y,hy,_,_,hY⟩ := tone_mem.mp hb
  have h3 := hh _ hX (by grind)
  have h4 := hh _ hY (by grind)
  have hz : z ∈ J := by grind
  refine ⟨z,hz,?_,?_⟩
  · intro hm
    obtain ⟨W,hw,_,_,hW⟩ := tone_mem.mp hm
    have := hh _ hW (by grind)
    grind
  intro hm
  obtain ⟨W,hw,_,_,hW⟩ := tone_mem.mp hm
  have := hh _ hW (by grind)
  grind

end
end CoverProduct
