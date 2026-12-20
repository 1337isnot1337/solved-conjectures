import Conjectures.PCFHallCount
import Mathlib.Combinatorics.Hall.Finite

/-! One Hall round with two copies of each available vertex. -/

namespace PCF

open Finset

variable {I V : Type} [Fintype I] [DecidableEq V]

theorem hall_two (D : I → Finset V)
    (expands : ∀ A : Finset I, A.card ≤ 2*(A.biUnion D).card) :
    ∃ f : I → V, (∀ i, f i ∈ D i) ∧ ∀ x, (univ.filter fun i => f i = x).card ≤ 2 := by
  let R := fun i => D i ×ˢ (univ : Finset (Fin 2))
  have hall (A : Finset I) : A.card ≤ (A.biUnion R).card := by
    have sub : (A.biUnion D) ×ˢ (univ : Finset (Fin 2)) ⊆ A.biUnion R := by
      intro q hq
      obtain ⟨hx,hy⟩ := mem_product.mp hq
      obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨hm,hy⟩⟩
    apply le_trans _ (card_le_card sub)
    simpa [card_product,mul_comm] using expands A
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  refine ⟨fun i => (g i).1,fun i => (mem_product.mp (mem i)).1,fun x => ?_⟩
  have count : (univ.filter fun i => (g i).1 = x).card ≤ (univ : Finset (Fin 2)).card := by
    apply card_le_card_of_injOn (fun i => (g i).2) (fun _ _ => mem_univ _)
    intro i hi j hj e
    exact inj (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)
  simpa using count

end PCF
