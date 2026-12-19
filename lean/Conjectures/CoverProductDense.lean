import Conjectures.CoverProductCovers

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

theorem System.hit_iff (g : System V E r) (T : Finset α) :
    Hits E T ↔ ¬ Contains E (V \ T) := by
  constructor
  · rintro h ⟨e,he,hs⟩
    obtain ⟨x,hx,ht⟩ := h he
    exact (mem_sdiff.mp (hs hx)).2 ht
  intro h e he
  by_contra hn
  exact h ⟨e,he,fun x hx => mem_sdiff.mpr ⟨g.inside he hx,fun ht => hn ⟨x,hx,ht⟩⟩⟩

theorem System.density (g : System V E r) (ht : Transversal V E k)
    (hn : V.card + 1 = k+i) : Dense V E i := by
  intro U hu hU
  by_contra hn'
  have hh : Hits E (V \ U) := by
    rw [g.hit_iff]
    exact fun he => hn' (he.mono (by grind))
  have hl := ht.2 _ sdiff_subset hh
  have he := card_sdiff_add_card_eq_card hu
  omega

theorem dense_hit (hd : Dense V E i) (hs : T ⊆ V) (ht : Hits E T) :
    V.card < T.card + i := by
  by_contra! h
  have he := card_sdiff_add_card_eq_card hs
  obtain ⟨e,hg,hf⟩ := hd (V \ T) sdiff_subset (by omega)
  obtain ⟨x,hx,hy⟩ := ht hg
  exact (mem_sdiff.mp (hf hx)).2 hy

theorem transversal_of_dense (g : System V E r) (hi : I ⊆ V)
    (hn : ¬ Contains E I) (hd : Dense V E (I.card+1)) :
    Transversal V E (V.card-I.card) := by
  refine ⟨⟨V \ I,sdiff_subset,?_,card_sdiff_of_subset hi⟩,fun T ht hu => ?_⟩
  · rw [g.hit_iff]
    exact fun he => hn (he.mono (by grind))
  have := dense_hit hd ht hu
  omega

theorem System.bounds (g : System V E r) (ht : Transversal V E k)
    (hv : r ≤ V.card) (hr : 1 ≤ r) : 1 ≤ k ∧ k+r ≤ V.card+1 := by
  obtain ⟨T,hs,hu,hc⟩ := ht.1
  have hv' : 0 < V.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hv'
  obtain ⟨e,he,_⟩ := g.through hx
  obtain ⟨y,_,hy⟩ := hu he
  have hT := card_pos.mpr (show T.Nonempty from ⟨y,hy⟩)
  obtain ⟨U,ha,hb⟩ := exists_subset_card_eq (show r-1 ≤ V.card by omega)
  have hh : Hits E (V \ U) := by
    intro f hf
    by_contra! hn
    have hu : f ⊆ U := by
      intro z hz
      have hx := g.inside hf hz
      have he := hn z hz
      grind
    have hc' := card_le_card hu
    rw [g.uniform hf] at hc'
    omega
  have hl := ht.2 _ sdiff_subset hh
  rw [card_sdiff_of_subset ha] at hl
  omega

end
end CoverProduct
