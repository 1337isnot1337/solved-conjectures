import Conjectures.CompoundTraceDecompose

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


theorem expand_row (E : I → I → ℝ) (r c : I → ℝ) (hi : i ∈ R) (C : Finset I) :
    Z E r c R C = r i * Z E r c (R.erase i) C +
      ∑ j ∈ C, E i j * Z E r c (R.erase i) (C.erase j) := by
  rw [← without E r c hi C]
  have he := sum_congr (s₁:=C) rfl (fun j hj => with_cell E r c hi hj)
  rw [← he]
  simp only [sum_filter]
  rw [sum_comm (s:=C),← sum_add_distrib]
  apply sum_congr rfl
  intro M hm
  have hf := mem_family.mp hm
  by_cases h : i ∈ rows M
  · obtain ⟨j,hj⟩ := mem_rows.mp h
    rw [sum_eq_single_of_mem j (hf.cell hj).2]
    · simp [h,hj]
    intro l _ hl
    exact ite_eq_right fun he => hl (hf.row he hj)
  have hh (j : I) : (i,j) ∉ M := fun hj => h (mem_rows.mpr ⟨j,hj⟩)
  simp [h,hh]

def flip (M : Finset (I × I)) := M.image Prod.swap

theorem mem_flip : (i,j) ∈ flip M ↔ (j,i) ∈ M := by simp [flip]

theorem flip_twice (M : Finset (I × I)) : flip (flip M) = M := by
  ext ⟨i,j⟩
  rw [mem_flip,mem_flip]

theorem Fits.flip (hm : Fits R C M) : Fits C R (CompoundTrace.flip M) := by
  refine ⟨?_,fun hx hy => hm.col (mem_flip.mp hx) (mem_flip.mp hy),
    fun hx hy => hm.row (mem_flip.mp hx) (mem_flip.mp hy)⟩
  rintro ⟨i,j⟩ h
  exact mem_product.mpr (hm.cell (mem_flip.mp h)).symm

theorem transpose (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) :
    Z E r c R C = Z (Function.swap E) c r C R := by
  refine sum_bij' (fun M _ => flip M) (fun M _ => flip M)
    (fun _ h => mem_family.mpr (mem_family.mp h).flip)
    (fun _ h => mem_family.mpr (mem_family.mp h).flip)
    (fun _ _ => flip_twice _) (fun _ _ => flip_twice _) ?_
  intro M _
  have hr : rows (flip M) = cols M := by ext; simp only [mem_rows,mem_cols,mem_flip]
  have hc : cols (flip M) = rows M := by ext; simp only [mem_rows,mem_cols,mem_flip]
  rw [weight,weight,hr,hc,flip,prod_image (Prod.swap_injective.injOn)]
  simpa only [Prod.fst_swap,Prod.snd_swap,Function.swap] using
    mul_right_comm (∏ p ∈ M, E p.1 p.2) (∏ i ∈ R \ rows M, r i) (∏ j ∈ C \ cols M, c j)

theorem expand_col (E : I → I → ℝ) (r c : I → ℝ) (R : Finset I) (hj : j ∈ C) :
    Z E r c R C = c j * Z E r c R (C.erase j) +
      ∑ i ∈ R, E i j * Z E r c (R.erase i) (C.erase j) := by
  simp only [transpose E r c]
  exact expand_row (Function.swap E) c r hj R

end
end CompoundTrace
