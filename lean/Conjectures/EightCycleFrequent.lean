import Conjectures.EightCycleRectangle

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

theorem colors [Fintype X] [DecidableEq X] [Fintype C] [Nonempty C]
    (hn : (Fintype.card X ^ n)^2 * Fintype.card C < Fintype.card C ^ (n*n)) :
    ∃ g : X × X → C, rectangle_free n g := by
  by_contra! h
  have he : (event fun g : X × X → C => ¬ rectangle_free n g) = univ :=
    eq_univ_of_forall fun g => mem_event.mpr (h g)
  have ht := bound_matrices (C:=C) (X:=X) n
  rw [he,card_univ] at ht
  exact (Nat.mul_lt_mul_of_pos_right hn Fintype.card_pos).not_ge ht

theorem frequent (A : Finset X) {B : Finset Y} (hb : B.Nonempty) (f : X → Y)
    (hf : ∀ x ∈ A, f x ∈ B) :
    ∃ y ∈ B, A.card ≤ B.card * #(A.filter fun x => f x = y) := by
  obtain ⟨y,hy,hmax⟩ := exists_max_image B (fun y => #(A.filter fun x => f x = y)) hb
  refine ⟨y,hy,fibers B f hf ?_⟩
  intro z hz S hs he
  apply le_trans _ (hmax z hz)
  exact card_le_card fun x hx => mem_filter.mpr ⟨hs hx,he x hx⟩

theorem repeat_value {A : Finset X} [Fintype Y] [Nonempty Y]
    (f : X → Y) (ha : Fintype.card Y * n ≤ A.card) :
    ∃ S ⊆ A, S.card = n ∧ ∃ y, ∀ x ∈ S, f x = y := by
  obtain ⟨y,_,hy⟩ := frequent A univ_nonempty f (fun _ _ => mem_univ _)
  rw [card_univ] at hy
  obtain ⟨S,hs,hn⟩ := exists_subset_card_eq (le_of_mul_le_mul_left (ha.trans hy) Fintype.card_pos)
  exact ⟨S,hs.trans (filter_subset _ _),hn,y,fun _ hx => (mem_filter.mp (hs hx)).2⟩

def side (R n : ℕ) := (R+1) * n + (R+1)^((R+1)*n) * n

theorem width {A : Finset X} [Fintype C] {B : Finset Y}
    (hc : Fintype.card C ≤ R) (ha : side R n ≤ A.card) (hb : side R n ≤ B.card) :
    ∃ H ⊆ B, Fintype.card C * n ≤ H.card ∧ Fintype.card (↥H → C) * n ≤ A.card := by
  unfold side at ha hb
  obtain ⟨H,hs,ht⟩ := exists_subset_card_eq (show (R+1)*n ≤ B.card by omega)
  refine ⟨H,hs,?_,?_⟩
  · rw [ht]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Fintype.card_fun,Fintype.card_coe,ht]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (show Fintype.card C ≤ R+1 by omega) _)) (by omega)

end
end EightCycle.Shifts
