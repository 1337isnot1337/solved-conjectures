import Conjectures.CoverProductDesign
import Conjectures.CoverProductBlocks

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t : ℕ}

variable (s : Design V M d)
include s

theorem Design.complementSystem (hn : V.card = r+d+1) :
    System V (complements V M) r := by
  refine ⟨fun e he => ?_,fun e he => ?_,fun x hx => ?_⟩
  · obtain ⟨B,_,rfl⟩ := mem_image.mp he
    exact sdiff_subset
  · obtain ⟨B,hb,rfl⟩ := mem_image.mp he
    have h := card_sdiff_add_card_eq_card (s.inside hb)
    rw [s.size hb] at h
    omega
  obtain ⟨B,hb,ho⟩ := s.omitOne hx
  exact ⟨V \ B,mem_image_of_mem _ hb,mem_sdiff.mpr ⟨hx,ho⟩⟩

theorem Design.dense (hn : V.card = r+d+1) : Dense V (complements V M) (r+1) := by
  intro U hu hc
  have hx := card_sdiff_add_card_eq_card hu
  obtain ⟨X,hs,ht,hl⟩ := exists_subsuperset_card_eq (sdiff_subset : V \ U ⊆ V)
    (show (V \ U).card ≤ d by omega) (by omega)
  obtain ⟨B,hb,ho⟩ := s.extend X ht hl
  exact ⟨V \ B,mem_image_of_mem _ hb,by grind⟩

theorem Design.common_complement (he : e ∈ complements V M) (hf : f ∈ complements V M) :
    ∃ x ∈ V, x ∉ e ∧ x ∉ f := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp he
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hf
  obtain ⟨x,hx⟩ := s.meet hb hc
  exact ⟨x,s.inside hb (mem_inter.mp hx).1,by grind⟩

theorem Design.high (hv : 0 < V.card) : ¬ Covers V (complements V M) 2 := by
  rintro ⟨N,hs,hc,h⟩
  obtain ⟨x,hx⟩ := card_pos.mp hv
  obtain ⟨e,he,_⟩ := mem_all.mp (h hx)
  obtain ⟨y,hy,ho,_⟩ := s.common_complement (hs he) (hs he)
  obtain ⟨f,hf,hyf⟩ := mem_all.mp (h hy)
  have hn : e ≠ f := by grind
  have hi := eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hf))
    (by rw [card_insert_of_notMem (by simpa using hn),card_singleton];exact hc)
  obtain ⟨z,hz,h₁,h₂⟩ := s.common_complement (hs he) (hs hf)
  obtain ⟨g,hg,hz'⟩ := mem_all.mp (h hz)
  rw [← hi] at hg
  grind

theorem Design.attain (hn : V.card = r+d+1) (hr : 3 ≤ r) (hd : d < r) :
    Parameters V (complements V M) r (d+1) 3 := by
  have h : Bad V (complements V M) r 1 d 1 :=
    ⟨s.complementSystem hn,by rw [one_mul];exact hn,s.dense hn,s.high (by omega),hr,le_rfl,hd⟩
  exact h.exact (by omega)

end
end CoverProduct
