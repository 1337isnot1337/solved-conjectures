import Conjectures.GrinshpanSeparated
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Grinshpan's several-variable coefficient

For r+1 variables the exponent vector, in increasing variable order,
is (k+1,…,k+r,n). The product uses f(zᵢ)−f(zⱼ) for i < j. A change
of sign in every Vandermonde factor and a cyclic row permutation
preserve the modulus of this coefficient.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Finset Metric
noncomputable section

variable {k r n m : ℕ}

private theorem vandermonde {R : Type} [CommRing R] (v : Fin m → R) :
    (Matrix.of fun i j : Fin m => v i ^ j.val).det =
      ∏ i, ∏ j ∈ Ioi i, (v j - v i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let B : Matrix (Fin (m+1)) (Fin (m+1)) R := Matrix.of fun i =>
      Fin.cons 1 (fun j => (v i - v 0)*v i ^ j.val)
    have he : (Matrix.of fun i j : Fin (m+1) => v i ^ j.val).det = B.det := by
      apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => v 0)
      · intro i
        simp [B]
      intro i j
      simp only [B,Matrix.of_apply,Fin.cons_succ,Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
    have hb : B.submatrix Fin.succ Fin.succ =
        Matrix.of (fun i j : Fin m => (v i.succ - v 0) *
          (Matrix.of fun a b : Fin m => v a.succ ^ b.val) i j) := by
      ext i j
      simp [B]
    have ht (j : Fin m) : B 0 j.succ = 0 := by simp [B]
    have hz : B 0 0 = 1 := by simp [B]
    rw [he,Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    simp only [ht,mul_zero,zero_mul,sum_const_zero,add_zero,hz,Fin.val_zero,pow_zero,one_mul]
    rw [show (0 : Fin (m+1)).succAbove = Fin.succ by exact Fin.succAbove_zero,hb,
      Matrix.det_mul_column,ih (fun i => v i.succ)]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.prod_Ioi_zero,Fin.prod_Ioi_succ]

/-- Lift a single formal Taylor series to each of the r+1 indeterminates. -/
def alternant (f : PowerSeries ℂ) (k r : ℕ) : MvPowerSeries (Fin (r+1)) ℂ :=
  (∏ i : Fin (r+1), inVariable f i ^ k) *
    ∏ i : Fin (r+1), ∏ j ∈ Ioi i, (inVariable f i - inVariable f j)

def exponents (k r n : ℕ) : Fin (r+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i = Fin.last r then n else k+(i.val+1))

private def parity (m : ℕ) : ℂ := ∏ i : Fin m, ∏ _j ∈ Ioi i, (-1:ℂ)

private theorem parity_norm (m : ℕ) : ‖parity m‖ = 1 := by
  simp [parity,norm_prod]

private theorem factor (f : PowerSeries ℂ) (k r : ℕ) :
    (Matrix.of fun i j : Fin (r+1) => inVariable f i ^ (k+j.val)).det =
      MvPowerSeries.C (parity (r+1)) * alternant f k r := by
  let v := fun i : Fin (r+1) => inVariable f i
  have he : (Matrix.of fun i j : Fin (r+1) => v i ^ (k+j.val)) =
      Matrix.of (fun i j => v i ^ k * (Matrix.of fun i j : Fin (r+1) => v i ^ j.val) i j) := by
    ext i j
    simp [pow_add]
  change (Matrix.of fun i j : Fin (r+1) => v i ^ (k+j.val)).det = _
  rw [he,Matrix.det_mul_column,vandermonde,alternant,mul_left_comm (MvPowerSeries.C _)]
  apply congrArg (fun a => (∏ i, v i ^ k)*a)
  unfold parity
  simp only [map_prod,← prod_mul_distrib,map_neg,map_one,neg_one_mul,neg_sub,v]

private theorem rotate_rows (f : PowerSeries ℂ) (k r n : ℕ) :
    (Matrix.of fun i j : Fin (r+1) => PowerSeries.coeff (exponents k r n i)
      (f^(k+j.val))) = (responseMatrix f k r n).submatrix (finRotate (r+1)) id := by
  ext i j
  have hex : exponents k r n i = if i = Fin.last r then n else k+(i.val+1) := by simp [exponents]
  simp only [hex,Matrix.of_apply,
    Matrix.submatrix_apply,responseMatrix,id_eq]
  by_cases hi : i = Fin.last r
  · rw [hi,finRotate_last,ite_eq_left rfl,ite_eq_left rfl]
  have hu : finRotate (r+1) i ≠ 0 := by
    rw [← finRotate_last (n:=r)]
    exact (finRotate _).injective.ne hi
  rw [ite_eq_right hi,ite_eq_right hu,coe_finRotate_of_ne_last hi]

theorem alternant_norm (f : PowerSeries ℂ) (k r n : ℕ) :
    ‖MvPowerSeries.coeff (exponents k r n) (alternant f k r)‖ =
      ‖(responseMatrix f k r n).det‖ := by
  have he := congrArg norm (powers_det f k (exponents k r n))
  rw [factor,MvPowerSeries.coeff_C_mul,norm_mul,parity_norm,one_mul,
    rotate_rows,Matrix.det_permute,norm_mul] at he
  rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate (r+1))) with hh|hh <;>
    simpa only [hh,Units.val_one,Units.val_neg,Int.cast_neg,Int.cast_one,norm_neg,norm_one,
      one_mul] using he

theorem Density.several_variables (h : Density) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F (ball 0 1)) (hi : Set.InjOn F (ball 0 1))
    (hf₀ : F 0 = 0) (hf₁ : deriv F 0 = 1) (hk : 0 < k) (hn : k+r < n) :
    ‖MvPowerSeries.coeff (exponents k r n) (alternant (taylor F) k r)‖ ≤ weight n (k+r) k := by
  rw [alternant_norm]
  exact h.determinant hf hi hf₀ hf₁ hk hn

theorem koebe_several_variables (hk : 0 < k) (hn : k+r < n) :
    ‖MvPowerSeries.coeff (exponents k r n) (alternant (taylor koebeMap) k r)‖ =
      weight n (k+r) k := by
  rw [alternant_norm]
  exact koebe_determinant hk hn

end
end Grinshpan.Flow.Radial.Loewner
