import Conjectures.CoverProductSeven

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Blocks.every_palette (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card)
    (ht : T ⊆ V) (ht' : T.card ≤ d+1) (h : Minimal M T)
    (hj : J ⊆ V \ T) (hc : J.card = d+2) : 2 ≤ (tones M T d J).card := by
  have hl := card_sdiff_add_card_eq_card ht
  obtain ⟨K,hk,hK,hm⟩ := palette_exists (h.lists g ht) (by omega)
  by_contra hu
  obtain ⟨A,ha,B,_,hA,hB,hU,h1,h2⟩ :=
    near_step (P:=fun X => 2 ≤ (tones M T d X).card) hk hj (hK.trans hc.symm) hm hu
  have hi := card_union_add_card_inter A B
  have hs := card_sdiff_add_card_inter A B
  obtain ⟨a,he⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  have ha' : a ∈ A \ B := by rw [he];simp
  have he' : A.erase a ⊆ B := by
    intro x hx
    by_contra hn
    have h' : x ∈ A \ B := mem_sdiff.mpr ⟨(mem_erase.mp hx).2,hn⟩
    rw [he] at h'
    exact (mem_erase.mp hx).1 (mem_singleton.mp h')
  have h' := g.two_tones hn ht h.hits ha (by omega) a (mem_sdiff.mp ha').1 h1
  exact h2 (h'.trans (card_le_card (tones_mono he')))

theorem Blocks.all_minimal (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card) (hd : d ≤ 6)
    (hb : B ∈ M) : d = 6 ∧ Minimal M B := by
  obtain ⟨T,ht,hT⟩ := g.minimal hb
  have hc := g.size hb
  have hl := (card_le_card ht).trans hc.le
  have he := g.seven hn (ht.trans (g.inside hb)) hl hT hd
  have heq := eq_of_subset_of_card_le ht (by omega)
  exact ⟨by omega,heq ▸ hT⟩

theorem Blocks.separate (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card) (hd : d ≤ 6)
    (ha : A ∈ M) (hb : B ∈ M) (hl : d ≤ (A ∩ B).card) : A = B := by
  obtain ⟨h6,h⟩ := g.all_minimal hn hd ha
  have hc := g.size ha
  have he := g.size hb
  have hs := g.inside ha
  have ht := union_subset hs (g.inside hb)
  have hi := card_union_add_card_inter A B
  have hh := card_sdiff_add_card_eq_card ht
  obtain ⟨J,hj,hc'⟩ := exists_subset_card_eq (show d+2 ≤ (V \ (A ∪ B)).card by omega)
  have hu : J ⊆ V \ A := by grind
  have hm := g.every_palette hn hs hc.le h hu hc'
  have h7 := seven_arithmetic hm hd (g.palette_count hn hs h.hits hu hc' hm)
  have hsub : tones M A d J ⊆ B := by
    intro x hx
    obtain ⟨X,hx,_,_,hX⟩ := tone_mem.mp hx
    have hdis : Disjoint X B := disjoint_left.mpr fun _ h1 h2 =>
      (mem_sdiff.mp (hj (hx h1))).2 (mem_union_right _ h2)
    exact g.touch hX hdis hb
  exact (eq_of_subset_of_card_le (tones_sub : tones M A d J ⊆ A) (by omega)).symm.trans
    (eq_of_subset_of_card_le hsub (by omega))

end
end CoverProduct
