import Conjectures.BksSkewNormality.DetCount
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NoncommRing

/-!
# Trace formulas for the moves of the determinant

With `A` the matrix of the determinant and `T k = A⁻¹ A_k`, the moves of `Fd` are traces of
polynomials in `M = T 1` and the diagonal matrix `S` of the column coordinates.
-/

open Finset Matrix

namespace BksSkewNormality

variable {h : ℕ}

/-- The matrix `A⁻¹ A_k`. -/
noncomputable def TT (l : ℕ → ℕ) (v : Fin h → ℤ) (k : ℤ) : Matrix (Fin h) (Fin h) ℝ :=
  (Mk l v 0)⁻¹ * Mk l v k

/-- The diagonal matrix of the column coordinates. -/
def Sd (v : Fin h → ℤ) : Matrix (Fin h) (Fin h) ℝ := Matrix.diagonal fun j => (v j : ℝ)

/-- The commutator of `S` and `M`. -/
noncomputable def Bd (l : ℕ → ℕ) (v : Fin h → ℤ) : Matrix (Fin h) (Fin h) ℝ :=
  Sd v * TT l v 1 - TT l v 1 * Sd v

section
variable {l : ℕ → ℕ} {v : Fin h → ℤ} (hF : Fd l v ≠ 0)
include hF

theorem adj_mul (B : Matrix (Fin h) (Fin h) ℝ) :
    (Mk l v 0).adjugate * B = Fd l v • ((Mk l v 0)⁻¹ * B) := by
  have hF' : (Mk l v 0).det ≠ 0 := hF
  rw [Fd, Matrix.inv_def, Matrix.smul_mul, smul_smul,
    Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.2 hF'), one_smul]

theorem Fd_update (i : Fin h) (j : Fin h) (k : ℤ) :
    Fd l (Function.update v i (v j + k)) = Fd l v * TT l v k i j := by
  have h1 : Fd l v * TT l v k i j = ((Mk l v 0).adjugate * Mk l v k) i j := by
    rw [adj_mul hF]; rfl
  rw [h1, Matrix.mul_apply]
  have h2 : ∑ x, (Mk l v 0).adjugate i x * Mk l v k x j =
      ((Mk l v 0).adjugate *ᵥ fun x => Mk l v k x j) i := rfl
  rw [h2, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Fd]
  congr 1; ext x y
  rw [Matrix.updateCol_apply]
  split_ifs with hy
  · subst hy; simp only [Mk, Matrix.of_apply, Function.update_self]; congr 1; ring
  · simp only [Mk, Matrix.of_apply, Function.update_of_ne hy]

theorem Fd_single_eq (a : Fin h) (k : ℤ) :
    Fd l (v + Pi.single a k) = Fd l v * TT l v k a a := by
  rw [← Fd_update hF]; congr 1; funext x
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx]

theorem Fd_two {a b : Fin h} (hab : a ≠ b) (k : ℤ) :
    Fd l (v + Pi.single a k + Pi.single b k) =
      Fd l v * (TT l v k a a * TT l v k b b - TT l v k a b * TT l v k b a) := by
  let U : Matrix (Fin h) (Fin 2) ℝ := Matrix.of fun i c =>
    if c = 0 then TT l v k i a - (1 : Matrix (Fin h) (Fin h) ℝ) i a
    else TT l v k i b - (1 : Matrix (Fin h) (Fin h) ℝ) i b
  let Z : Matrix (Fin 2) (Fin h) ℝ := Matrix.of fun c j =>
    if c = 0 then (1 : Matrix (Fin h) (Fin h) ℝ) a j else (1 : Matrix (Fin h) (Fin h) ℝ) b j
  have hA : Mk l v 0 * TT l v k = Mk l v k := by
    rw [TT, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF), Matrix.one_mul]
  have h1 : Mk l (v + Pi.single a k + Pi.single b k) 0 = Mk l v 0 * (1 + U * Z) := by
    have e1 : Mk l v 0 * U = Matrix.of fun i c =>
        if c = 0 then Mk l v k i a - Mk l v 0 i a else Mk l v k i b - Mk l v 0 i b := by
      ext i c
      rw [Matrix.mul_apply, Matrix.of_apply]
      have e2 : ∀ d, ∑ j, Mk l v 0 i j * (TT l v k j d - (1 : Matrix (Fin h) (Fin h) ℝ) j d) =
          Mk l v k i d - Mk l v 0 i d := fun d => by
        simp only [mul_sub, sum_sub_distrib]
        rw [← Matrix.mul_apply, ← Matrix.mul_apply, hA, Matrix.mul_one]
      split_ifs with hc
      · rw [← e2]; simp only [U, Matrix.of_apply, hc, ite_true]
      · rw [← e2]; simp only [U, Matrix.of_apply, hc, ite_false]
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, e1]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Z, Matrix.of_apply, ite_true, one_ne_zero, ite_false, Matrix.one_apply, Mk,
      Pi.add_apply, Pi.single_apply]
    by_cases h1 : j = a
    · subst h1
      simp only [ite_true, hab, hab.symm, ite_false]
      rw [show (l i : ℤ) - i - (v j + k + 0) - 0 = (l i : ℤ) - i - v j - k by ring]; ring
    · by_cases h2 : j = b
      · subst h2
        simp only [ite_true, h1, Ne.symm h1, ite_false]
        rw [show (l i : ℤ) - i - (v j + 0 + k) - 0 = (l i : ℤ) - i - v j - k by ring]; ring
      · simp only [h1, h2, Ne.symm h1, Ne.symm h2, ite_false]; simp
  rw [Fd, h1, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  have e3 : ∀ c d : Fin 2, (1 + Z * U : Matrix (Fin 2) (Fin 2) ℝ) c d =
      TT l v k (if c = 0 then a else b) (if d = 0 then a else b) := by
    intro c d
    rw [Matrix.add_apply, Matrix.mul_apply]
    fin_cases c <;> fin_cases d <;> simp [Z] <;> simp [U, Matrix.one_apply, hab, hab.symm]
  simp only [e3, ite_true, one_ne_zero, ite_false]
  rfl

theorem conj_eq : (Mk l v 0)⁻¹ * Matrix.diagonal (fun i : Fin h => (l i : ℝ) - i) =
    (TT l v 1 + Sd v) * (Mk l v 0)⁻¹ := by
  have h1 := Mk_succ l v 0
  have hu : IsUnit (Mk l v 0).det := isUnit_iff_ne_zero.2 hF
  have h2 : TT l v 1 + Sd v =
      (Mk l v 0)⁻¹ * Matrix.diagonal (fun i : Fin h => (l i : ℝ) - i) * Mk l v 0 := by
    rw [TT, show (1 : ℤ) = 0 + 1 by ring, h1]
    simp only [Int.cast_zero, zero_smul, sub_zero, Matrix.mul_sub]
    rw [← Matrix.mul_assoc _ (Mk l v 0), Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
      ← Matrix.mul_assoc]
    simp [Sd]
  rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

theorem TT_succ (k : ℤ) : TT l v (k + 1) =
    TT l v 1 * TT l v k + Sd v * TT l v k - TT l v k * Sd v - (k : ℝ) • TT l v k := by
  rw [TT, Mk_succ, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, conj_eq hF, Matrix.mul_smul,
    ← Matrix.mul_assoc _ (Mk l v k), Matrix.mul_assoc _ _ (Mk l v k), Matrix.add_mul]
  rfl

theorem trace_M : (TT l v 1).trace = ∑ i : Fin h, ((l i : ℝ) - i) - ∑ j, (v j : ℝ) := by
  have h1 := sum_Fd_one l v
  simp only [Fd_single_eq hF] at h1
  rw [← mul_sum, mul_comm] at h1
  have := mul_right_cancel₀ hF h1
  rw [Matrix.trace]; simp only [Matrix.diag_apply]
  rw [this]; push_cast; rfl

theorem trace_MS : ((TT l v 1 + Sd v) * (TT l v 1 + Sd v)).trace =
    ∑ i : Fin h, ((l i : ℝ) - i) ^ 2 := by
  have hu : IsUnit (Mk l v 0).det := isUnit_iff_ne_zero.2 hF
  have h2 : TT l v 1 + Sd v =
      (Mk l v 0)⁻¹ * Matrix.diagonal (fun i : Fin h => (l i : ℝ) - i) * Mk l v 0 := by
    rw [conj_eq hF, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  set D := Matrix.diagonal (fun i : Fin h => (l i : ℝ) - i)
  have h3 : (Mk l v 0)⁻¹ * D * Mk l v 0 * ((Mk l v 0)⁻¹ * D * Mk l v 0) =
      (Mk l v 0)⁻¹ * (D * D * Mk l v 0) := by
    calc _ = (Mk l v 0)⁻¹ * D * (Mk l v 0 * (Mk l v 0)⁻¹) * D * Mk l v 0 := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hu]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [h2, h3, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact sum_congr rfl fun i _ => (sq _).symm

/-- The traces of `T 2`, `T 3`, `T 4` and `(T 2)²`. -/
theorem traces : ∃ m3 m4 : ℝ,
    (TT l v 2).trace = (TT l v 1 * TT l v 1).trace - (TT l v 1).trace ∧
    (TT l v 3).trace = m3 - 3 * (TT l v 1 * TT l v 1).trace + 2 * (TT l v 1).trace ∧
    (TT l v 2 * TT l v 2).trace = m4 - 2 * m3 + (TT l v 1 * TT l v 1).trace +
      (Bd l v * Bd l v).trace ∧
    (TT l v 4).trace = m4 - 6 * m3 + 11 * (TT l v 1 * TT l v 1).trace - 6 * (TT l v 1).trace -
      (Bd l v * Bd l v).trace := by
  have t2 := TT_succ hF 1
  have t3 := TT_succ hF 2
  have t4 := TT_succ hF 3
  norm_num at t2 t3 t4
  rw [Bd]
  generalize Sd v = S at *
  generalize TT l v 1 = M at *
  refine ⟨(M * M * M).trace, (M * M * M * M).trace, ?_, ?_, ?_, ?_⟩
  all_goals
    have r3 : ∀ a b c : Matrix (Fin h) (Fin h) ℝ, (a * b * c).trace = (b * c * a).trace :=
      fun a b c => by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have r4 : ∀ a b c d : Matrix (Fin h) (Fin h) ℝ,
        (a * b * c * d).trace = (b * c * d * a).trace := fun a b c d => by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [t4, t3, t2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, ← Matrix.mul_assoc]
  · linarith [Matrix.trace_mul_comm S M]
  all_goals
    linarith [Matrix.trace_mul_comm S M, r3 S S M, r3 S M S, r3 S M M, r3 M S S, r3 M S M,
      r3 M M S, r4 S S S M, r4 S S M S, r4 S S M M, r4 S M S S, r4 S M S M, r4 S M M S, r4 S M M M,
      r4 M S S S, r4 M S S M, r4 M S M S, r4 M S M M, r4 M M S S, r4 M M S M, r4 M M M S]
end

end BksSkewNormality
