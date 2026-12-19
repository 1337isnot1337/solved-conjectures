import Conjectures.CompoundTraceEigen
import Mathlib.Tactic.FieldSimp

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}


theorem scaled_le (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < d i) :
    radius A ≤ scaledSum A d := by
  have hn (i j : I) : 0 ≤ d i * (d j)⁻¹ * A i j :=
    mul_nonneg (mul_nonneg (hd i).le (inv_nonneg.mpr (hd j).le)) (hA i j)
  have hr (i : I) : 0 ≤ ∑ j, d i * (d j)⁻¹ * A i j := sum_nonneg fun _ _ => hn _ _
  refine radius_le (sum_nonneg fun _ _ => hr _) ?_
  intro z hz
  obtain ⟨w,hw,he⟩ := eigen.mp hz
  have hw' : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨k,hk⟩ := hw'
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => d j * ‖w j‖) ⟨k,mem_univ _⟩
  have hp : 0 < d i * ‖w i‖ := (mul_pos (hd k) (norm_pos_iff.mpr hk)).trans_le (hi k (mem_univ _))
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j, d i * (d j)⁻¹ * A i j)
    (fun a _ => hr a) (mem_univ i))
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = d i * ‖∑ j, (A i j : ℂ)*w j‖ := by rw [he,norm_mul];ring
    _ ≤ d i * ∑ j, A i j * ‖w j‖ := by
      apply mul_le_mul_of_nonneg_left _ (hd i).le
      exact norm_sum_le_of_le _ fun j _ => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA i j)]
    _ ≤ _ := by
      rw [mul_sum,sum_mul]
      apply sum_le_sum
      intro j _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (hn i j))
      apply le_of_eq
      have hj := hd j
      field_simp

end
end CompoundTrace
