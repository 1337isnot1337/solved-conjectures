import Conjectures.YanPengSymQuotient
import Conjectures.YanPengBalanceCount

/-! Counting edges and stars one fiber at a time over the quotient. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}

  {c : V → Fin q} {H : Graph (Fin q)}

omit [DecidableEq V] in
theorem QuotientData.count (h : QuotientData r F G W c H) :
    G.card ≤ ∑ D ∈ H, ∏ i ∈ D, (part c W i).card := by
  have maps : Set.MapsTo (fun e : Finset V => e.image c) ↑G ↑H :=
    fun _ he => h.edges _ he
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_le_sum fun D _ => ?_
  rw [← transversals_card]
  apply card_le_card
  intro e he
  obtain ⟨mem,eq⟩ := mem_filter.mp he
  exact mem_transversals.mpr ⟨h.onW _ mem,h.cross _ mem,eq⟩

theorem QuotientData.star_count (h : QuotientData r F G W c H) (x : V) :
    degree G x ≤ ∑ D ∈ star H (c x), ∏ i ∈ D.erase (c x), (part c W i).card := by
  have maps : Set.MapsTo (fun e : Finset V => e.image c) ↑(star G x) ↑(star H (c x)) := by
    intro e he
    obtain ⟨mem,hx⟩ := mem_star.mp he
    exact mem_star.mpr ⟨h.edges _ mem,mem_image_of_mem _ hx⟩
  rw [degree,card_eq_sum_card_fiberwise maps]
  refine sum_le_sum fun D _ => ?_
  rw [← transversals_card]
  refine card_le_card_of_injOn (fun e : Finset V => e.erase x) ?_ ?_
  · intro e he
    obtain ⟨mem,eq⟩ := mem_filter.mp he
    obtain ⟨edge,hx⟩ := mem_star.mp mem
    exact transversal_erase hx (mem_transversals.mpr ⟨h.onW _ edge,h.cross _ edge,eq⟩)
  · intro e he f hf eq
    have a := (mem_star.mp (mem_filter.mp he).1).2
    have b := (mem_star.mp (mem_filter.mp hf).1).2
    exact (insert_erase a).symm.trans ((congrArg (insert x) eq).trans (insert_erase b))

end
end YanPengSparsePerfection.Turan
