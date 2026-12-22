import Conjectures.CompoundTraceGraph

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


theorem graph_of_fits (hm : Fits R C M) (hr : rows M = R) (hc : cols M = C) :
    ∃ e : ↥C ≃ ↥R, graph e = M := by
  have hx (j : C) : ∃ i : R, (i.val,j.val) ∈ M := by
    obtain ⟨i,hi⟩ := mem_cols.mp (show j.val ∈ cols M from hc.symm ▸ j.property)
    exact ⟨⟨i,(hm.cell hi).1⟩,hi⟩
  choose f hf using hx
  have hi : Function.Injective f := by
    intro j k h
    have hj := hf j
    rw [h] at hj
    exact Subtype.ext (hm.row hj (hf k))
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨j,hj⟩ := mem_rows.mp (show i.val ∈ rows M from hr.symm ▸ i.property)
    exact ⟨⟨j,(hm.cell hj).2⟩,Subtype.ext (hm.col (hf _) hj)⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨e,Subset.antisymm ?_ ?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact hf j
  rintro ⟨i,j⟩ hj
  let k : C := ⟨j,(hm.cell hj).2⟩
  exact mem_image.mpr ⟨k,mem_univ _,Prod.ext (hm.col (hf k) hj) rfl⟩

theorem nonsaturated (hm : Fits R C M) (hn : ¬(rows M = R ∧ cols M = C)) :
    weight E 0 0 R C M = 0 := by
  have he : ¬ (R ⊆ rows M ∧ C ⊆ cols M) :=
    fun h => hn ⟨Subset.antisymm hm.rows_sub h.1,Subset.antisymm hm.cols_sub h.2⟩
  unfold weight
  rcases not_and_or.mp he with hr|hc
  · obtain ⟨i,hi,hj⟩ := not_subset.mp hr
    rw [prod_eq_zero (mem_sdiff.mpr ⟨hi,hj⟩) (show (0 : I → ℝ) i = 0 from rfl),mul_zero,zero_mul]
  obtain ⟨j,hj,hi⟩ := not_subset.mp hc
  rw [prod_eq_zero (mem_sdiff.mpr ⟨hj,hi⟩) (show (0 : I → ℝ) j = 0 from rfl),mul_zero]

theorem perfect_sum (E : I → I → ℝ) (R C : Finset I) :
    perfect E R C = ∑ e : ↥C ≃ ↥R, ∏ j : C, E (e j) j := by
  let q := fun M => rows M = R ∧ cols M = C
  unfold perfect Z
  rw [← sum_filter_add_sum_filter_not _ q,sum_eq_zero (s:=(family R C).filter (fun M => ¬q M))
    (fun _ h => nonsaturated (mem_family.mp (mem_filter.mp h).1) (mem_filter.mp h).2),add_zero]
  symm
  apply sum_bij (fun e _ => graph e)
  · exact fun e _ => mem_filter.mpr ⟨mem_family.mpr (graph_fits e),graph_rows e,graph_cols e⟩
  · exact fun _ _ _ _ h => graph_inj h
  · intro M h
    obtain ⟨ha,hr,hc⟩ := mem_filter.mp h
    obtain ⟨e,he⟩ := graph_of_fits (mem_family.mp ha) hr hc
    exact ⟨e,mem_univ _,he⟩
  exact fun e _ => (graph_weight E e).symm

end
end CompoundTrace
