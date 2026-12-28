import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

/-!
# Projections onto column spaces, as matrices

For a square real matrix `C` this file produces the matrix of the orthogonal projection onto the
column space of `C`. It also contains the Frobenius inner product as a double sum.
-/

namespace OneCrossSetPairs

open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- The Frobenius inner product of two square real matrices. -/
def fr (A B : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

lemma fr_eq_trace (A B : Matrix ι ι ℝ) : fr A B = trace (Aᵀ * B) := by
  simp only [fr, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm

lemma fr_comm (A B : Matrix ι ι ℝ) : fr A B = fr B A := by
  simp only [fr, mul_comm]

lemma fr_add_left (A B D : Matrix ι ι ℝ) : fr (A + B) D = fr A D + fr B D := by
  simp only [fr, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma fr_sub_left (A B D : Matrix ι ι ℝ) : fr (A - B) D = fr A D - fr B D := by
  simp only [fr, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma fr_smul_left (t : ℝ) (A D : Matrix ι ι ℝ) : fr (t • A) D = t * fr A D := by
  simp only [fr, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma fr_add_right (A B D : Matrix ι ι ℝ) : fr D (A + B) = fr D A + fr D B := by
  rw [fr_comm, fr_add_left, fr_comm A, fr_comm B]

lemma fr_sub_right (A B D : Matrix ι ι ℝ) : fr D (A - B) = fr D A - fr D B := by
  rw [fr_comm, fr_sub_left, fr_comm A, fr_comm B]

lemma fr_smul_right (t : ℝ) (A D : Matrix ι ι ℝ) : fr D (t • A) = t * fr D A := by
  rw [fr_comm, fr_smul_left, fr_comm]

lemma fr_self_nonneg (A : Matrix ι ι ℝ) : 0 ≤ fr A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The Cauchy–Schwarz inequality for the Frobenius inner product. -/
lemma fr_sq_le (A B : Matrix ι ι ℝ) : fr A B ^ 2 ≤ fr A A * fr B B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [fr, Fintype.sum_prod_type, sq] using h

lemma fr_mul_left {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (A B : Matrix ι ι ℝ) :
    fr (P * A) B = fr A (P * B) := by
  rw [fr_eq_trace, fr_eq_trace, transpose_mul, hP, Matrix.mul_assoc]

variable [DecidableEq ι]

/-- The matrix of the orthogonal projection onto the column space of `C`. -/
theorem exists_projection (C : Matrix ι ι ℝ) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ P * C = C ∧ trace P = C.rank := by
  let T := toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)
  let U : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range (T C)
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := (U.starProjection : _ →L[ℝ] _)
  have hmem : ∀ x, f x ∈ U := fun x => U.starProjection_apply_mem x
  have hfix : ∀ x ∈ U, f x = x := fun x hx => U.starProjection_eq_self_iff.2 hx
  let P : Matrix ι ι ℝ := T.symm f
  have hTP : T P = f := T.apply_symm_apply f
  have hmul : ∀ A B : Matrix ι ι ℝ, T (A * B) = T A ∘ₗ T B := by
    intro A B
    ext x i
    simp [T, toEuclideanLin, Matrix.mulVec_mulVec]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · have hent : ∀ i j, P i j = inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (f (EuclideanSpace.single j (1 : ℝ))) := by
      intro i j
      rw [← hTP]
      simp [T, toEuclideanLin, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]
    ext i j
    rw [transpose_apply, hent, hent, real_inner_comm]
    exact U.starProjection_isSymmetric _ _
  · apply T.injective
    rw [hmul, hTP]
    ext1 x
    exact hfix _ (hmem x)
  · apply T.injective
    rw [hmul, hTP]
    ext1 x
    exact hfix _ ⟨x, rfl⟩
  · have hproj : LinearMap.IsProj U f := ⟨hmem, hfix⟩
    have h1 := hproj.trace
    have h2 : LinearMap.trace ℝ _ f = trace P := by
      rw [← hTP, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun ι ℝ).toBasis]
      congr 1
      ext i j
      simp [T, toEuclideanLin, LinearMap.toMatrix_apply]
    rw [← h2, h1, C.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis]
    rfl

end OneCrossSetPairs
