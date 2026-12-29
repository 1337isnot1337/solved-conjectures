import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Exponential
import Conjectures.WangYangFussNarayanaMatrix

/-!
# Determinant inequalities

Hadamard's inequality for complex matrices, in the square form and in the form for Gram
determinants, and the bounds (3) and (4) of the written proof, which come from the Cauchy–Binet
formula.
-/

open Finset Matrix
open scoped ComplexOrder

namespace DiscriminantsAndCapacity

/-- Hadamard's inequality for Gram determinants: `det (B Bᴴ)` is at most the product of the squared
norms of the rows of `B`. -/
theorem norm_det_gram_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : Matrix ι κ ℂ) : ‖(B * Bᴴ).det‖ ≤ ∏ i, ∑ j, ‖B i j‖ ^ 2 := by
  classical
  have hdiag : ∀ (C : Matrix ι κ ℂ) (i : ι), (C * Cᴴ) i i = ((∑ j, ‖C i j‖ ^ 2 : ℝ) : ℂ) := by
    intro C i
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply]
    exact Complex.mul_conj' _
  by_cases h0 : ∃ i, ∑ j, ‖B i j‖ ^ 2 = 0
  · obtain ⟨i, hi⟩ := h0
    have hrow : ∀ j, B i j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hi j (mem_univ j)
      simpa using this
    have hdet : (B * Bᴴ).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hrow, zero_mul]
    rw [hdet, norm_zero]
    positivity
  · push Not at h0
    set s : ι → ℝ := fun i => ∑ j, ‖B i j‖ ^ 2 with hs
    have hspos : ∀ i, 0 < s i := fun i =>
      lt_of_le_of_ne (by simp only [hs]; positivity) (Ne.symm (h0 i))
    set d : ι → ℂ := fun i => ((Real.sqrt (s i))⁻¹ : ℝ) with hd
    set C : Matrix ι κ ℂ := Matrix.diagonal d * B with hC
    have hpsd : (C * Cᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
    have hCrow : ∀ i, ∑ j, ‖C i j‖ ^ 2 = 1 := by
      intro i
      have : ∀ j, ‖C i j‖ ^ 2 = (s i)⁻¹ * ‖B i j‖ ^ 2 := by
        intro j
        rw [hC, Matrix.diagonal_mul, norm_mul, mul_pow, hd]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
        rw [Real.sq_sqrt (hspos i).le]
      simp_rw [this, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (hspos i).ne'
    have hH := hpsd.isHermitian
    have htr : ∑ i, hH.eigenvalues i = Fintype.card ι := by
      have h1 := hH.trace_eq_sum_eigenvalues
      have h2 : (C * Cᴴ).trace = (Fintype.card ι : ℂ) := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, hdiag, hCrow]
        simp
      rw [h2] at h1
      have h3 := congrArg Complex.re h1
      simpa using h3.symm
    have hdetC : ‖(C * Cᴴ).det‖ ≤ 1 := by
      rw [hH.det_eq_prod_eigenvalues, norm_prod]
      calc ∏ i, ‖((hH.eigenvalues i : ℝ) : ℂ)‖ ≤ ∏ i, Real.exp (hH.eigenvalues i - 1) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
            rw [Complex.norm_real, Real.norm_of_nonneg (hpsd.eigenvalues_nonneg i)]
            linarith [Real.add_one_le_exp (hH.eigenvalues i - 1)]
        _ = 1 := by
            rw [← Real.exp_sum, Finset.sum_sub_distrib, htr]
            simp
    have hfac : (C * Cᴴ).det = (∏ i, d i) * (B * Bᴴ).det * star (∏ i, d i) := by
      rw [hC, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
      rw [show diagonal d * B * (Bᴴ * diagonal (star d)) = diagonal d * (B * Bᴴ) * diagonal (star d)
        by simp only [Matrix.mul_assoc]]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      simp
    have hdn : ‖∏ i, d i‖ ^ 2 = (∏ i, s i)⁻¹ := by
      rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hd, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
      rw [Real.sq_sqrt (hspos i).le]
    rw [hfac, norm_mul, norm_mul, norm_star] at hdetC
    have hP : 0 < ∏ i, s i := Finset.prod_pos fun i _ => hspos i
    have : (∏ i, s i)⁻¹ * ‖(B * Bᴴ).det‖ ≤ 1 := by rw [← hdn]; linarith
    rwa [inv_mul_le_iff₀ hP, mul_one] at this

/-- Hadamard's inequality for square matrices. -/
theorem norm_det_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖A i j‖ ^ 2 := by
  have h := norm_det_gram_le A
  rwa [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, ← sq] at h

/-- Hadamard's inequality with a bound for the squared norms of the rows. -/
theorem norm_det_sq_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (b : ι → ℝ) (h : ∀ i, ∑ j, ‖A i j‖ ^ 2 ≤ b i) : ‖A.det‖ ^ 2 ≤ ∏ i, b i :=
  (norm_det_sq_le A).trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h i)

/-- The square part of `B` with the columns in `S`, where `S` has `k` elements. -/
private noncomputable def colPart {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℂ) (s : Finset (Fin N)) :
    ℂ := if hs : s.card = k then (B.submatrix id (s.orderEmbOfFin hs)).det else 0

private noncomputable def rowPart {k N : ℕ} (C : Matrix (Fin N) (Fin k) ℂ) (s : Finset (Fin N)) :
    ℂ := if hs : s.card = k then (C.submatrix (s.orderEmbOfFin hs) id).det else 0

private lemma det_mul_eq {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℂ) (C : Matrix (Fin N) (Fin k) ℂ) :
    (B * C).det = ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, colPart B s * rowPart C s := by
  rw [Conjectures.WangYangFussNarayana.det_mul_cauchyBinet]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold colPart rowPart
  split_ifs <;> simp

private lemma sum_colPart {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℂ) :
    ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ‖colPart B s‖ ^ 2 = ‖(B * Bᴴ).det‖ := by
  have h : (B * Bᴴ).det =
      ((∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ‖colPart B s‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_mul_eq]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have : rowPart Bᴴ s = star (colPart B s) := by
      unfold colPart rowPart
      split_ifs with hs
      · rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_submatrix]
      · simp
    rw [this]
    exact Complex.mul_conj' _
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The two determinant bounds combined: if the rows of `B` have squared norms at most `u i`, and
the row `α` of `C` has squared norm at most `k * w α`, then
`|det (B C)|² ≤ ∏ u i * (k ^ k * ∏ (1 + w α))`. -/
theorem norm_det_mul_sq_le {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℂ) (C : Matrix (Fin N) (Fin k) ℂ)
    (u : Fin k → ℝ) (w : Fin N → ℝ) (hw : ∀ α, 0 ≤ w α)
    (hB : ∀ i, ∑ α, ‖B i α‖ ^ 2 ≤ u i) (hC : ∀ α, ∑ j, ‖C α j‖ ^ 2 ≤ k * w α) :
    ‖(B * C).det‖ ^ 2 ≤ (∏ i, u i) * ((k : ℝ) ^ k * ∏ α, (1 + w α)) := by
  have h1 : ‖(B * C).det‖ ^ 2 ≤
      (∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ‖colPart B s‖ ^ 2) *
        ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ‖rowPart C s‖ ^ 2 := by
    rw [det_mul_eq]
    calc _ ≤ (∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ‖colPart B s‖ * ‖rowPart C s‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => (norm_mul _ _).le)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ‖colPart B s‖ ^ 2 ≤ ∏ i, u i := by
    rw [sum_colPart]
    exact (norm_det_gram_le B).trans
      (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hB i)
  have h3 : ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ‖rowPart C s‖ ^ 2 ≤
      (k : ℝ) ^ k * ∏ α, (1 + w α) := by
    calc _ ≤ ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, (k : ℝ) ^ k * ∏ α ∈ s, w α := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsc : s.card = k := (Finset.mem_powersetCard.1 hs).2
          rw [rowPart, dite_eq_left hsc]
          refine (norm_det_sq_le_of_le _ (fun i => (k : ℝ) * w (s.orderEmbOfFin hsc i))
            fun i => ?_).trans ?_
          · exact hC _
          · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            refine le_of_eq ?_
            congr 1
            have := Finset.prod_image (s := (univ : Finset (Fin k))) (g := s.orderEmbOfFin hsc)
              (f := w) (fun a _ b _ hab => (s.orderEmbOfFin hsc).injective hab)
            rw [← this, Finset.image_orderEmbOfFin_univ]
      _ ≤ ∑ s ∈ (univ : Finset (Fin N)).powerset, (k : ℝ) ^ k * ∏ α ∈ s, w α := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hs).1) fun s _ _ => ?_
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun α _ => hw α)
      _ = _ := by rw [← Finset.mul_sum, ← Finset.prod_one_add]
  refine h1.trans (mul_le_mul h2 h3 (by positivity) ?_)
  exact Finset.prod_nonneg fun i _ => le_trans (by positivity) (hB i)

end DiscriminantsAndCapacity
