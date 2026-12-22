import Conjectures.Asides.Xkcd2529Repeat
import Conjectures.Asides.Xkcd2529Window

/-! # Counting visits to a translate of the pattern box -/

namespace MarbleWalk.Patterns
open Finset Slots
open scoped Classical
noncomputable section

def visits (w : Path) (x : Point) :=
  (range w.length).filter fun i => -x + site w i ∈ box

def Sparse (f : Bool) (r : ℕ) (w : Path) :=
  ¬Has f w ∧ ∀ x, (visits w x).card ≤ r

variable {w : Path} {x : Point} {i j m n r : ℕ} {f : Bool}

theorem mem_visits : i ∈ visits w x ↔ i < w.length ∧ -x + site w i ∈ box := by
  simp only [visits,mem_filter,mem_range]

theorem sparse_local (f : Bool) (r : ℕ) : LocalEvent (Sparse f r) := by
  intro w y h
  refine ⟨fun he => h.1 (he.shifted y),fun x => ?_⟩
  refine le_trans (card_le_card ?_) (h.2 (y+x))
  intro i hi
  obtain ⟨hi,hp⟩ := mem_visits.mp hi
  have hi' : i < (shift y w).length := by simpa
  apply mem_visits.mpr
  refine ⟨hi',?_⟩
  rw [site_eq hi] at hp
  rw [site_eq hi']
  simp only [shift,List.getElem_map,neg_add_rev,add_assoc,neg_add_cancel_left]
  exact hp

theorem visits_card (hw : w.Nodup) (x : Point) : (visits w x).card ≤ box.card := by
  refine card_le_card_of_injOn (fun i => -x + site w i)
    (fun i hi => (mem_visits.mp hi).2) ?_
  intro i hi j hj e
  exact site_inj hw (mem_visits.mp hi).1 (mem_visits.mp hj).1 (add_left_cancel e)

theorem sparse_one (f : Bool) : weight 1 (Sparse f 1) ≤ Real.exp (-4) := by
  have he : (space 1).filter (Sparse f 1) = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨hw,_,h⟩ := mem_filter.mp hw
    have hs := mem_space.mp hw
    have hs' : range w.length ⊆ visits w 0 := by
      intro i hi
      have hi' := mem_range.mp hi
      refine mem_visits.mpr ⟨hi',?_⟩
      rw [neg_zero,zero_add,site_eq hi',box,mem_product,mem_Icc,mem_Icc]
      have := hs.diamond _ (List.getElem_mem hi')
      omega
    have := (card_le_card hs').trans (h 0)
    rw [card_range,hs.1] at this
    omega
  rw [weight,volume_eq,he,card_empty,Nat.cast_zero,mul_zero]
  exact (Real.exp_pos _).le

theorem piece_infix (w : Path) (i m : ℕ) : piece w i m <:+: w :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem shift_visits (w : Path) (x : Point) (i m : ℕ) :
    (visits (piece w i m) x).image (i+·) ⊆ visits w x := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  obtain ⟨h,h'⟩ := mem_visits.mp hk
  have he := h
  rw [piece,List.length_take,List.length_drop] at he
  have hi : i+k < w.length := by omega
  refine mem_visits.mpr ⟨hi,?_⟩
  rw [site_eq hi]
  rw [site_eq h] at h'
  simp only [piece,List.getElem_take,List.getElem_drop] at h'
  exact h'

theorem full_box (h : Sparse f (r+1) w) (he : ¬Sparse f r (piece w i m)) :
    ∃ x, r < (visits w x).card ∧ ∀ j ∈ visits w x, i ≤ j ∧ j < i+m := by
  have no : ¬Has f (piece w i m) := fun hh => h.1 (hh.lift (piece_infix _ _ _))
  obtain ⟨x,hx⟩ := not_forall.mp (fun g => he ⟨no,g⟩)
  have hv := h.2 x
  have eq : (visits (piece w i m) x).image (i+·) = visits w x := by
    apply eq_of_subset_of_card_le (shift_visits _ _ _ _)
    rw [card_image_of_injective _ (add_right_injective i)]
    omega
  refine ⟨x,?_,?_⟩
  · rw [← eq,card_image_of_injective _ (add_right_injective i)]
    omega
  intro j hj
  rw [← eq] at hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  have := (mem_visits.mp hk).1
  rw [piece,List.length_take] at this
  omega

end
end MarbleWalk.Patterns
