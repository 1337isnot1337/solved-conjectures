import Conjectures.CoverProductUniversal

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def Choice (V : Finset α) (E : Finset (Finset α)) (q : ℕ) (x : α) :=
  Universal V E x ∧ Loose V E q x

theorem Bad.boundary (g : Bad V E r q d 1) :
    ∃ x y, Choice V E q x ∧ Choice V E q y ∧ x ≠ y := by
  have hr := g.large
  by_cases h : ∃ a b, Apart V E a b
  · obtain ⟨a,b,s⟩ := h
    obtain ⟨_,T,ht,hc,hl⟩ := s.reserved g
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < T.card)
    obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset α).card < T.card by rw [card_singleton];omega)
    exact ⟨x,y,⟨s.universal g (ht hx),hl _ hx⟩,⟨s.universal g (ht hy),hl _ hy⟩,by grind⟩
  have hu : ∀ z ∈ V, Universal V E z := by
    refine fun z hz => ⟨hz,fun w hw => ?_⟩
    by_cases he : z = w
    · subst w
      obtain ⟨e,he,hu⟩ := g.sys.through hz
      exact ⟨e,he,hu,hu⟩
    by_contra hn
    exact h ⟨z,w,hz,hw,he,hn⟩
  have hn := g.order
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < V.card)
  obtain ⟨x,hx,_⟩ := g.has_loose hz
  obtain ⟨y,hy,hne⟩ := g.has_loose hx.1
  exact ⟨x,y,⟨hu _ hx.1,hx⟩,⟨hu _ hy.1,hy⟩,hne.symm⟩

theorem Apart.only (s : Apart V E a b) (g : Bad V E r q d 1)
    (hx : x ∈ V) (hxa : x ≠ a) (hxb : x ≠ b) : Universal V E x :=
  s.universal g (rest_mem.mpr ⟨hx,hxa,hxb⟩)

theorem Apart.all_loose (s : Apart V E a b) (g : Bad V E r 1 d 1)
    (hx : x ∈ V) (hxa : x ≠ a) (hxb : x ≠ b) : Choice V E 1 x :=
  ⟨s.only g hx hxa hxb,(s.first g).2 _ (rest_mem.mpr ⟨hx,hxa,hxb⟩)⟩

end
end CoverProduct
