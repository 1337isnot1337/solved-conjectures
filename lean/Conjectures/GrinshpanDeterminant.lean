import Conjectures.GrinshpanNormalization
import Conjectures.GrinshpanKoebeSharp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Lyzzaik–Styer determinant

There are r+1 columns, indexed by the powers k through k+r.
The row indices are n,k+1,…,k+r. Replacing column zero by the
combination prescribed by the truncated k-th power of the inverse
preserves the determinant. Its first column then has a single possible
nonzero entry, and the complementary minor is unit lower triangular.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Finset PowerSeries Metric
noncomputable section

variable {f g : PowerSeries ℂ} {k r n : ℕ}

def responseMatrix (f : PowerSeries ℂ) (k r n : ℕ) :
    Matrix (Fin (r+1)) (Fin (r+1)) ℂ :=
  Matrix.of fun i j => coeff (if i = 0 then n else k+i.val) (f^(k+j.val))

private theorem triangular {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (h₁ : ∀ i, M i i = 1) (h₀ : ∀ i j, i < j → M i j = 0) : M.det = 1 := by
  induction m with
  | zero => exact Matrix.det_fin_zero
  | succ m ih =>
    have hu := ih (M.submatrix Fin.succ Fin.succ) (fun i => h₁ i.succ)
      (fun i j hij => h₀ i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    have hh (j : Fin m) : M 0 j.succ = 0 := h₀ _ _ (Fin.succ_pos j)
    simp [hh,hu,h₁]

theorem det_response (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1)
    (g₀ : constantCoeff g = 0) (g₁ : coeff 1 g = 1)
    (he : ∀ i ≤ k+r, coeff i (initial f (g^k) (k+r)) = if i = k then 1 else 0) :
    (responseMatrix f k r n).det = coeff n (initial f (g^k) (k+r)) := by
  let A := responseMatrix f k r n
  let c (j : Fin (r+1)) := coeff (k+j.val) (g^k)
  let B := A.updateCol 0 (fun i => ∑ j, c j • A i j)
  have hc : c 0 = 1 := by simp [c,power_diag g₀,g₁]
  have hb : B.det = A.det := by
    unfold B
    rw [Matrix.det_updateCol_sum,hc,one_smul]
  have hcol (i : Fin (r+1)) :
      B i 0 = coeff (if i = 0 then n else k+i.val) (initial f (g^k) (k+r)) := by
    let m := if i = 0 then n else k+i.val
    have hl : ∑ j ∈ range k, coeff j (g^k) * coeff m (f^j) = 0 :=
      sum_eq_zero fun j hj => by rw [power_zero g₀ (mem_range.mp hj),zero_mul]
    unfold B
    rw [Matrix.updateCol_self,initial_coeff,Nat.add_assoc k r 1,sum_range_add,hl,zero_add,
      ← Fin.sum_univ_eq_sum_range]
    rfl
  have hrow (i j : Fin r) :
      B i.succ j.succ = coeff (k+i.succ.val) (f^(k+j.succ.val)) := by
    unfold B
    rw [Matrix.updateCol_ne (Fin.succ_ne_zero j)]
    simp [A,responseMatrix]
  have hu : (B.submatrix Fin.succ Fin.succ).det = 1 := by
    apply triangular
    · intro i
      rw [Matrix.submatrix_apply,hrow,power_diag h₀,h₁,one_pow]
    intro i j hij
    rw [Matrix.submatrix_apply,hrow,Fin.val_succ,Fin.val_succ,power_zero h₀ (by omega)]
  have hz (i : Fin r) : B i.succ 0 = 0 := by
    rw [hcol,ite_eq_right (Fin.succ_ne_zero i),Fin.val_succ,he _ (by omega),
      ite_eq_right (by omega : k+(i.val+1) ≠ k)]
  change A.det = _
  rw [← hb,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [hz,hu,hcol 0]

private theorem column (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) (k r : ℕ) :
    ∀ i ≤ k+r, coeff i (initial f ((rev f)^k) (k+r)) = if i = k then 1 else 0 := by
  intro i hi
  rw [initial_low h₀ hi,initial_subst h₀,subst_pow (HasSubst.of_constantCoeff_zero' h₀),
    rev_left h₀ h₁,coeff_X_pow]

theorem Density.determinant (h : Density) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F (ball 0 1)) (hi : Set.InjOn F (ball 0 1))
    (hf₀ : F 0 = 0) (hf₁ : deriv F 0 = 1) (hk : 0 < k) (hn : k+r < n) :
    ‖(responseMatrix (taylor F) k r n).det‖ ≤ weight n (k+r) k := by
  have h₀ : constantCoeff (taylor F) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [taylor_coeff,hf₀]
  have h₁ : coeff 1 (taylor F) = 1 := by simp [taylor_coeff,hf₁]
  have he := column h₀ h₁ k r
  rw [det_response h₀ h₁ (rev_const _) (rev_linear h₀ h₁) he]
  obtain ⟨_,_,ha⟩ := h.approximates hf hi hf₀ hf₁
  let q := trunc (k+r+1) ((rev (taylor F))^k)
  have hq : q.natDegree ≤ k+r := Nat.le_of_lt_succ (natDegree_trunc_lt _ _)
  have hb := ha.bound q hq hn
  unfold q at hb
  rw [poly] at hb
  have hu : k ∈ Icc 1 (k+r) := mem_Icc.mpr ⟨hk,by omega⟩
  rw [sum_eq_single_of_mem k hu] at hb
  · rw [he k (by omega),ite_eq_left rfl,norm_one,mul_one] at hb
    exact hb
  intro i hi' hi
  rw [he i (mem_Icc.mp hi').2,ite_eq_right hi,norm_zero,mul_zero]

theorem koebe_determinant (hk : 0 < k) (hn : k+r < n) :
    ‖(responseMatrix (taylor koebeMap) k r n).det‖ = weight n (k+r) k := by
  have h₀ : constantCoeff (embed koebe) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,embed_coeff,coeff_zero_eq_constantCoeff_apply,
      koebe_zero,Complex.ofReal_zero]
  have h₁ : coeff 1 (embed koebe) = 1 := by rw [embed_coeff,koebe_one,Complex.ofReal_one]
  have g₀ : constantCoeff (embed inverse) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,embed_coeff,coeff_zero_eq_constantCoeff_apply,
      inverse_zero,Complex.ofReal_zero]
  have g₁ : coeff 1 (embed inverse) = 1 := by rw [embed_coeff,inverse_one,Complex.ofReal_one]
  have hp : k ≤ k+r := by omega
  have he : ∀ i ≤ k+r, coeff i (initial (embed koebe) ((embed inverse)^k) (k+r)) =
      if i = k then 1 else 0 := by
    intro i hi
    rw [← map_pow,← embed_initial,embed_coeff,koebe_response hk hp,ite_eq_right (not_lt.mpr hi),
      mul_zero,add_zero]
    split <;> simp
  rw [koebeMap_taylor,det_response h₀ h₁ g₀ g₁ he,← map_pow,← embed_initial,
    embed_coeff,koebe_response hk hp,ite_eq_left hn,ite_eq_right (by omega : n ≠ k),
    zero_add,Complex.norm_real,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Real.norm_eq_abs,abs_of_pos (weight_pos hk hp hn)]

end
end Grinshpan.Flow.Radial.Loewner
