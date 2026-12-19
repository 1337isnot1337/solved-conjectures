import Conjectures.CoverProductMinimal

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
open scoped Classical

def tones (M : Finset (Finset α)) (T : Finset α) (d : ℕ) (J : Finset α) :=
  T.filter (fun a => ∃ X, Paint M T J d X a)

theorem tone_mem : a ∈ tones M T d J ↔ ∃ X, Paint M T J d X a := by
  rw [tones,mem_filter]
  exact and_iff_right_of_imp fun ⟨_,h⟩ => h.2.2.1

theorem tones_sub : tones M T d J ⊆ T := filter_subset _ _

theorem tones_mono (hs : X ⊆ Y) : tones M T d X ⊆ tones M T d Y := by
  intro a ha
  obtain ⟨Z,hz,hc,ht,he⟩ := tone_mem.mp ha
  exact tone_mem.mpr ⟨Z,hz.trans hs,hc,ht,he⟩

theorem Paint.add (hp : Paint M T U d X a) (hs : X ⊆ J) : a ∈ tones M T d J :=
  tone_mem.mpr ⟨X,hs,hp.2⟩

omit [DecidableEq α] in
theorem two_cards (hx : x ∈ X) (hy : y ∈ X) (h : x ≠ y) : 2 ≤ X.card := by
  classical
  have hh := card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [card_insert_of_notMem (by simpa using h),card_singleton] at hh
  exact hh

omit [DecidableEq α] in
theorem some_two (h : 2 ≤ X.card) : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset α).card < X.card by rw [card_singleton];omega)
  exact ⟨x,hx,y,hy,by grind⟩

theorem palette_exists (s : Lists U d (Paint M T U d)) (hn : d+2 ≤ U.card) :
    ∃ J ⊆ U, J.card = d+2 ∧ 2 ≤ (tones M T d J).card := by
  obtain ⟨X,Y,a,b,hx,hy,hab⟩ := s.mixed
  have hs := hx.1
  have ht := hy.1
  have hc := hx.2.1
  have hd := hy.2.1
  by_cases h : Paint M T U d Y a
  · obtain ⟨J,hJ,hj,he⟩ := exists_subsuperset_card_eq ht (by omega) hn
    exact ⟨J,hj,he,two_cards (h.add hJ) (hy.add hJ) hab⟩
  obtain ⟨A,ha,B,hb,h1,h2,hu,ha',hb'⟩ :=
    near_step (P:=fun Z => Paint M T U d Z a) hs ht (hc.trans hd.symm) hx h
  obtain ⟨c,hc'⟩ := s.total _ hb (by omega)
  obtain ⟨J,hs,hj,he⟩ := exists_subsuperset_card_eq (union_subset ha hb) (by omega) hn
  exact ⟨J,hj,he,two_cards (ha'.add (subset_union_left.trans hs))
    (hc'.add (subset_union_right.trans hs)) (fun h' => hb' (h'.symm ▸ hc'))⟩

end
end CoverProduct
