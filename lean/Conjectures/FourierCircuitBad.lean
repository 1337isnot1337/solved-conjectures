import Conjectures.FourierCircuitRelation

namespace FourierDim.Circuits
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
variable {L U V : Finset G}

/-- If the chosen representation of x uses only the opposite side, delete
x and that representation. The larger side remains at least as large. -/
theorem relation_pair (nz : 0 ∉ L) (l : U ⊆ L) (r : V ⊆ L) (dis : Disjoint U V)
    (u : U.Nonempty) (size : U.card + V.card ≤ 8) (le : V.card ≤ U.card)
    (eq : ∑ y ∈ U, y = ∑ y ∈ V, y) :
    ∃ x ∈ U, ∃ y ∈ U, y ≠ x ∧ y ∈ partners L x := by
  induction U using Finset.strongInductionOn generalizing V with
  | _ U ih =>
    obtain ⟨x,xu⟩ := u
    have nx : x ≠ 0 := fun e => nz (e ▸ l xu)
    have big : 1 < U.card := by
      by_contra! small
      have e : U = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr xu)
        (by rwa [card_singleton])).symm
      rw [e,sum_singleton] at eq
      have v := singleton_sum (le.trans small) eq.symm nx
      exact disjoint_left.mp dis xu (by simp [v])
    obtain ⟨T,t,sub⟩ := relation l r xu dis size eq
    by_cases meet : ∃ y ∈ T, y ∈ U.erase x
    · obtain ⟨y,yt,yu⟩ := meet
      exact ⟨x,xu,y,(mem_erase.mp yu).2,(mem_erase.mp yu).1,mem_biUnion.mpr ⟨T,t,yt⟩⟩
    have tv : T ⊆ V :=
      fun y m => (mem_union.mp (sub m)).resolve_left fun e => meet ⟨y,m,e⟩
    have eqT := (mem_reps.mp t).2.2.1
    have pos : 0 < T.card := by
      rw [card_pos,nonempty_iff_ne_empty]
      rintro rfl
      exact nx (by simpa using eqT.symm)
    have eq' : ∑ y ∈ U.erase x, y = ∑ y ∈ V \ T, y := by
      rw [sum_erase_eq_sub xu,eq,eq_comm,eq_sub_iff_add_eq,← eqT,sum_sdiff tv]
    have subV : V \ T ⊆ V := sdiff_subset
    have n := card_erase_of_mem xu
    have m := card_sdiff_of_subset tv
    obtain ⟨a,p,b,q,c⟩ := ih (U.erase x) (erase_ssubset xu)
      ((erase_subset _ _).trans l) (subV.trans r)
      (dis.mono (erase_subset _ _) subV) (card_pos.mp (by omega)) (by omega) (by omega) eq'
    exact ⟨a,mem_of_mem_erase p,b,mem_of_mem_erase q,c⟩

end FourierDim.Circuits
