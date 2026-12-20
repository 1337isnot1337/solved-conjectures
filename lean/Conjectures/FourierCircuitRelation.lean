import Conjectures.FourierCircuitSeven

namespace FourierDim.Circuits
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G] {L U V : Finset G} {x : G}

omit [DecidableEq G] in
theorem minimal_rep (sub : U ⊆ L) (len : U.card ≤ 7) (eq : ∑ y ∈ U, y = x) :
    ∃ T ∈ reps L x 7, T ⊆ U := by
  let A := U.powerset.filter fun T => ∑ y ∈ T, y = x
  have u : U ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),eq⟩
  obtain ⟨T,t,best⟩ := exists_min_image A card ⟨_,u⟩
  have s := mem_powerset.mp (mem_filter.mp t).1
  refine ⟨T,mem_reps.mpr ⟨(card_le_card s).trans len,s.trans sub,(mem_filter.mp t).2,?_⟩,s⟩
  intro W w e
  exact eq_of_subset_of_card_le w (best _ (mem_filter.mpr ⟨mem_powerset.mpr (w.trans s),e⟩))

variable [Module (ZMod 2) G]

/-- The other labels in two disjoint equal sums represent any chosen label. -/
theorem relation (l : U ⊆ L) (r : V ⊆ L) (m : x ∈ U) (dis : Disjoint U V)
    (size : U.card + V.card ≤ 8) (eq : ∑ y ∈ U, y = ∑ y ∈ V, y) :
    ∃ T ∈ reps L x 7, T ⊆ U.erase x ∪ V := by
  have d : Disjoint (U.erase x) V := dis.mono_left (erase_subset _ _)
  refine minimal_rep (union_subset ((erase_subset _ _).trans l) r) ?_ ?_
  · rw [card_union_of_disjoint d,card_erase_of_mem m]
    have := card_pos.mpr (show U.Nonempty from ⟨x,m⟩)
    omega
  rw [sum_union d,← eq,← add_sum_erase U (fun y => y) m,add_left_comm]
  have twice (y : G) : y+y = 0 := by
    have one : (1 : ZMod 2) + 1 = 0 := by decide
    calc
      _ = ((1 : ZMod 2) + 1) • y := by rw [add_smul,one_smul]
      _ = _ := by rw [one,zero_smul]
  rw [twice,add_zero]

end FourierDim.Circuits
