import Conjectures.UlamEmbedRows
import Conjectures.UlamEmbedGain

namespace Ulam.Embed
open Finset Function PCF Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {R : System V} {U D : Finset V}
    {N : ℝ} {r : ℕ}

def candidates (R : System V) (U D : Finset V) (r : ℕ) (f : V → V) :=
  U.filter fun y => r ≤ (hits D (nbr R y) f).card

theorem candidates_change (a : V) (f g : V → V) (h : ∀ x, x ≠ a → f x = g x) :
    candidates R U D r f ⊆ candidates R U D r g ∪
      if a ∈ D then nbr R (f a) else ∅ := by
  intro y hy
  obtain ⟨uy,size⟩ := mem_filter.mp hy
  by_cases m : y ∈ if a ∈ D then nbr R (f a) else ∅
  · exact mem_union_right _ m
  refine mem_union_left _ (mem_filter.mpr ⟨uy,size.trans (card_le_card ?_)⟩)
  intro x hx
  obtain ⟨d,hx⟩ := mem_filter.mp hx
  have ne : x ≠ a := by
    rintro rfl
    rw [ite_eq_left d] at m
    exact m (nbr_symm hx)
  exact mem_filter.mpr ⟨d,h x ne ▸ hx⟩

theorem candidate_loss (q : Pairs R) (small : ∀ x, (degree R x:ℝ) ≤ N^690)
    (a : V) (f g : V → V) (h : ∀ x, x ≠ a → f x = g x) :
    ((candidates R U D r f).card:ℝ) - (candidates R U D r g).card ≤
      if a ∈ D then N^690 else 0 := by
  have c := (card_le_card (candidates_change (U:=U) (r:=r) (R:=R) (D:=D) a f g h)).trans
    (card_union_le _ _)
  by_cases d : a ∈ D
  · rw [ite_eq_left d,q.nbr_card] at c
    rw [ite_eq_left d,sub_le_iff_le_add']
    exact (Nat.cast_le.mpr c).trans (by rw [Nat.cast_add]; exact add_le_add le_rfl (small _))
  · rw [ite_eq_right d,card_empty,add_zero] at c
    rw [ite_eq_right d,sub_nonpos]
    exact_mod_cast c

theorem candidate_changes (q : Pairs R) (small : ∀ x, (degree R x:ℝ) ≤ N^690)
    (U D : Finset V) (r : ℕ) :
    Changes (fun a => if a ∈ D then N^690 else 0)
      (fun f => -((candidates R U D r f).card:ℝ)) := by
  intro a f g h
  rw [neg_sub_neg,abs_sub_le_iff]
  exact ⟨candidate_loss q small a g f (fun x hx => (h x hx).symm),
    candidate_loss q small a f g h⟩

end
end Ulam.Embed
