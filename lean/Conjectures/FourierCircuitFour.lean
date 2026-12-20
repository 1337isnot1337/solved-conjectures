import Conjectures.FourierCircuitBad

namespace FourierDim.Circuits
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
variable {L Q : Finset G}

/-- Cancel the common labels in two sums. On the four-element side of
the remaining relation, some pair belongs to a short circuit. -/
theorem bad_pair (nz : 0 ∉ L) (m : Q ∈ L.powersetCard 4) (h : BadFour L Q) :
    ∃ x ∈ Q, ∃ y ∈ Q, y ≠ x ∧ y ∈ partners L x := by
  obtain ⟨T,t,len,ne,eq⟩ := h
  obtain ⟨l,size⟩ := mem_powersetCard.mp m
  have u : (Q \ T).Nonempty := sdiff_nonempty.mpr fun sub =>
    ne (eq_of_subset_of_card_le sub (by omega)).symm
  have dis : Disjoint (Q \ T) (T \ Q) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have one := card_sdiff_add_card_inter Q T
  have two := card_sdiff_add_card_inter T Q
  rw [inter_comm T Q] at two
  rw [← sum_inter_add_sum_sdiff T Q (fun y => y),
    ← sum_inter_add_sum_sdiff Q T (fun y => y),inter_comm T Q] at eq
  obtain ⟨x,xm,y,ym,z⟩ := relation_pair nz (sdiff_subset.trans l) (sdiff_subset.trans t)
    dis u (by omega) (by omega) (add_left_cancel eq.symm)
  exact ⟨x,(mem_sdiff.mp xm).1,y,(mem_sdiff.mp ym).1,z⟩

end FourierDim.Circuits
