import Conjectures.CompoundTraceSeries

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable {p q : ℕ}

theorem counts_eq (E : I → I → ℝ) (r c : I → ℝ) (R C : Finset I) (p : ℕ) :
    counts E r c R C p =
      ∑ M ∈ family R C, if M.card = p then weight E r c R C M else 0 := by
  simp only [counts,series,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]

theorem weight_nn (hE : Positive E) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) :
    0 ≤ weight E r c R C M :=
  mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => hE _ _)
    (prod_nonneg fun _ _ => hr _)) (prod_nonneg fun _ _ => hc _)

theorem counts_nn (hE : Positive E) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (R C : Finset I) (p : ℕ) : 0 ≤ counts E r c R C p := by
  rw [counts_eq]
  exact sum_nonneg fun _ _ => ite_nonneg (weight_nn hE hr hc) le_rfl

theorem witness (h : counts E r c R C p ≠ 0) :
    ∃ M, Fits R C M ∧ M.card = p ∧ weight E r c R C M ≠ 0 := by
  rw [counts_eq] at h
  obtain ⟨M,hM,hw⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases he : M.card = p
  · rw [ite_eq_left he] at hw
    exact ⟨M,mem_family.mp hM,he,hw⟩
  simp [he] at hw

theorem Fits.row_count (hm : Fits R C M) : (rows M).card = M.card := by
  apply card_image_of_injOn
  rintro ⟨a,b⟩ ha ⟨x,y⟩ hx (e : a = x)
  subst x
  exact Prod.ext rfl (hm.row ha hx)

theorem free_row (hE : Positive E) (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hp : counts E r c R C p ≠ 0) (hq : counts E r c R C (q+1) ≠ 0) (hle : p ≤ q) :
    ∃ i ∈ R, 0 < counts E r c (R.erase i) C p := by
  obtain ⟨M,hm,he,hw⟩ := witness hp
  obtain ⟨N,hn,hf,_⟩ := witness hq
  have h : (rows M).card < R.card := by
    apply lt_of_lt_of_le _ (card_le_card hn.rows_sub)
    rw [hm.row_count,hn.row_count,he,hf]
    omega
  obtain ⟨i,hi,hf⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨i,hi,?_⟩
  rw [no_row_eq hi (hm.skip hf)] at hw
  have h0 := right_ne_zero_of_mul hw
  rw [counts_eq]
  refine lt_of_lt_of_le ?_ (single_le_sum
    (f := fun N => if N.card = p then weight E r c (R.erase i) C N else 0)
    (fun _ _ => ite_nonneg (weight_nn hE hr hc) le_rfl) (mem_family.mpr (hm.skip hf)))
  rw [ite_eq_left he]
  exact lt_of_le_of_ne (weight_nn hE hr hc) (Ne.symm h0)

end
end CompoundTrace
