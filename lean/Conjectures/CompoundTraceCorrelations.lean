import Conjectures.CompoundTraceBipartite

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


def Across (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) :=
  ∀ i ∈ R, ∀ j ∈ C, Z E r c (R.erase i) C * Z E r c R (C.erase j) ≤
    Z E r c R C * Z E r c (R.erase i) (C.erase j)

def Same (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) :=
  ∀ i ∈ R, ∀ l ∈ R, i ≠ l → Z E r c R C * Z E r c ((R.erase i).erase l) C ≤
    Z E r c (R.erase i) C * Z E r c (R.erase l) C

theorem same_step (hE : Positive E)
    (ih : ∀ i ∈ R, Across E r c (R.erase i) C) : Same E r c R C := by
  intro i hi l hl hil
  rw [expand_row E r c hi,
    expand_row E r c (mem_erase.mpr ⟨hil,hi⟩ : i ∈ R.erase l),
    erase_right_comm (s:=R) (a:=l) (b:=i),add_mul,mul_add,sum_mul,mul_sum]
  apply add_le_add
  · exact le_of_eq (by ring)
  apply sum_le_sum
  intro j hj
  have h := ih i hi l (mem_erase.mpr ⟨hil.symm,hl⟩) j hj
  rw [mul_assoc,mul_left_comm (Z E r c (R.erase i) C),mul_comm (Z E r c (R.erase i) (C.erase j))]
  exact mul_le_mul_of_nonneg_left h (hE i j)

theorem across_step (hE : Positive E)
    (hn : ∀ i ∈ R, Same (Function.swap E) c r C (R.erase i)) : Across E r c R C := by
  intro i hi j hj
  rw [expand_row E r c hi (C.erase j),expand_row E r c hi C,mul_add,add_mul,mul_sum,sum_mul]
  apply add_le_add
  · exact le_of_eq (by ring)
  rw [← add_sum_erase C (fun k => E i k * Z E r c (R.erase i) (C.erase k) *
    Z E r c (R.erase i) (C.erase j)) hj]
  refine le_add_of_nonneg_of_le ?_ ?_
  · rw [mul_assoc]
    exact mul_nonneg (hE i j) (mul_self_nonneg _)
  apply sum_le_sum
  intro k hk
  obtain ⟨hkj,hkc⟩ := mem_erase.mp hk
  have h := hn _ hi j hj k hkc hkj.symm
  simp only [← transpose E r c] at h
  rw [mul_left_comm _ (E i k),mul_assoc (E i k),mul_comm (Z E r c (R.erase i) (C.erase k))]
  exact mul_le_mul_of_nonneg_left h (hE i k)

end
end CompoundTrace
