import Conjectures.CompoundTracePacking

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

theorem row_bound (hA : ∀ i j, 0 ≤ A i j) (h : 0 ≤ L) (hl : ∀ i, ∑ j, A i j ≤ L) :
    radius A ≤ L := by
  refine radius_le h fun z hz => ?_
  obtain ⟨w,hw,he⟩ := eigen.mp hz
  have hw' : ∃ i, w i ≠ 0 := by
    by_contra! h'
    exact hw (funext h')
  obtain ⟨k,hk⟩ := hw'
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => ‖w j‖) ⟨k,mem_univ _⟩
  have hp := (norm_pos_iff.mpr hk).trans_le (hi k (mem_univ _))
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ‖∑ j, (A i j : ℂ) * w j‖ := by rw [he,norm_mul]
    _ ≤ ∑ j, A i j * ‖w i‖ := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA i j)]
      exact mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (hA i j)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hl i) hp.le

theorem face_bound (k : Degree I) : Fintype.card (Face I k) ≤ 2 ^ Fintype.card I := by
  rw [← Fintype.card_finset]
  exact Fintype.card_subtype_le _

theorem entry_bound (hE : Positive E) (hL : 1 ≤ L) (hb : ∀ i j, E i j ≤ L)
    {k : Degree I} (x y : Face I k) :
    compound E k x y ≤ (Fintype.card I).factorial * L ^ Fintype.card I := by
  let f := Fintype.equivFinOfCardEq (show Fintype.card ↥(active x) = k.val by
    rw [Fintype.card_coe,active_card])
  let g := Fintype.equivFinOfCardEq (show Fintype.card ↥(active y) = k.val by
    rw [Fintype.card_coe,active_card])
  rw [entry E x y f.symm g.symm]
  unfold Matrix.permanent
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k.val), ∏ _j : Fin k.val, L := by
      exact sum_le_sum fun _ _ => prod_le_prod₀ (fun _ _ => hE _ _) (fun _ _ => hb _ _)
    _ ≤ _ := by
      rw [prod_const,card_univ,Fintype.card_fin,sum_const,card_univ,Fintype.card_perm,
        Fintype.card_fin,nsmul_eq_mul]
      have h0 := zero_le_one.trans hL
      have hk : k.val ≤ Fintype.card I := Nat.le_of_lt_succ k.isLt
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hk)
        (pow_le_pow_right₀ hL hk) (pow_nonneg h0 _) (by positivity)

end
end CompoundTrace
