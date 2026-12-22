import Conjectures.UlamOddDefs
import Conjectures.UlamPair

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

open Duo
variable [DecidableEq V] {T U e : Finset V} {x : V} {z : ℝ}

def around (A : System V) (T : Finset V) :=
  (A.filter fun e => T ⊆ e).image fun e => e \ T

theorem mem_around : e ∈ around A T ↔ Disjoint e T ∧ e ∪ T ∈ A := by
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨i,j⟩ := mem_filter.mp hf
    exact ⟨sdiff_disjoint,by rwa [sdiff_union_of_subset j]⟩
  rintro ⟨d,i⟩
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨i,subset_union_right⟩,?_⟩
  exact union_sdiff_cancel_right d

theorem around_card (A : System V) (T : Finset V) : (around A T).card = codegree A T := by
  apply card_image_of_injOn
  intro e he f hf eq
  change e \ T = f \ T at eq
  rw [← sdiff_union_of_subset (mem_filter.mp he).2,
    ← sdiff_union_of_subset (mem_filter.mp hf).2,eq]

theorem around_empty (A : System V) : around A ∅ = A := by
  ext e
  simp [mem_around]

theorem around_insert (hx : x ∉ T) :
    around A (insert x T) = around (link A x) T := by
  ext e
  simp [mem_around,mem_link,disjoint_insert_right,hx,union_insert,
    and_assoc,and_comm]

theorem Uniform.around (a : Uniform r A) (T : Finset V) :
    Uniform (r-T.card) (Odd.around A T) := by
  intro e he
  obtain ⟨d,i⟩ := mem_around.mp he
  have eq := a _ i
  rw [card_union_of_disjoint d] at eq
  omega

theorem restore (eq : T.card = U.card) (hit : Hit (around A T) (around B U) z) :
    Hit A B z := by
  induction T using Finset.induction_on generalizing A B U with
  | empty =>
    have h : U = ∅ := card_eq_zero.mp eq.symm
    rwa [h,around_empty,around_empty] at hit
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx] at eq
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by omega)
    have e : T.card = (U.erase y).card := by rw [card_erase_of_mem hy]; omega
    rw [around_insert hx,← insert_erase hy,around_insert (notMem_erase y U)] at hit
    exact (ih e hit).lift

end
end Ulam.Odd
