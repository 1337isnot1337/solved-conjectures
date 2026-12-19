import Conjectures.CompoundTraceInsert

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


theorem free_eq (R S : Finset I) (i : I) :
    R \ insert i S = R.erase i \ S := by
  ext a
  simp [and_assoc,and_left_comm]

theorem no_row_eq (hi : i ∈ R) (hm : Fits (R.erase i) C M) :
    weight E r c R C M = r i * weight E r c (R.erase i) C M := by
  have h : R \ rows M = insert i (R.erase i \ rows M) := by
    ext a
    by_cases ha : a = i
    · simp [ha,hi,hm.no_row]
    simp [ha]
  unfold weight
  rw [h,prod_insert (by simp)]
  ring

theorem insert_weight (hm : Fits (R.erase i) (C.erase j) M) :
    weight E r c R C (insert (i,j) M) =
      E i j * weight E r c (R.erase i) (C.erase j) M := by
  have hn : (i,j) ∉ M := fun h => hm.no_row (mem_rows.mpr ⟨j,h⟩)
  unfold weight rows cols
  simp only [prod_insert hn,image_insert,free_eq]
  ring

theorem without (E : I → I → ℝ) (r c : I → ℝ) (hi : i ∈ R) (C : Finset I) :
    (∑ M ∈ family R C with i ∉ rows M, weight E r c R C M) =
      r i * Z E r c (R.erase i) C := by
  have he : (family R C).filter (fun M => i ∉ rows M) = family (R.erase i) C := by
    ext M
    simp only [mem_filter,mem_family]
    exact ⟨fun h => h.1.skip h.2,fun h => ⟨h.keep,h.no_row⟩⟩
  rw [he,Z,mul_sum]
  exact sum_congr rfl fun _ hm => no_row_eq hi (mem_family.mp hm)

theorem with_cell (E : I → I → ℝ) (r c : I → ℝ) (hi : i ∈ R) (hj : j ∈ C) :
    (∑ M ∈ family R C with (i,j) ∈ M, weight E r c R C M) =
      E i j * Z E r c (R.erase i) (C.erase j) := by
  rw [Z,mul_sum]
  refine sum_bij' (fun M _ => M.erase (i,j)) (fun M _ => insert (i,j) M) ?_ ?_ ?_ ?_ ?_
  · intro M hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    exact mem_family.mpr ((mem_family.mp ha).remove hb)
  · intro M hm
    exact mem_filter.mpr ⟨mem_family.mpr ((mem_family.mp hm).new_cell hi hj),mem_insert_self _ _⟩
  · exact fun _ hm => insert_erase (mem_filter.mp hm).2
  · intro M hm
    exact erase_insert (fun h => (mem_family.mp hm).no_row (mem_rows.mpr ⟨j,h⟩))
  intro M hm
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  have hu := insert_weight (E:=E) (r:=r) (c:=c) ((mem_family.mp ha).remove hb)
  rwa [insert_erase hb] at hu

end
end CompoundTrace
