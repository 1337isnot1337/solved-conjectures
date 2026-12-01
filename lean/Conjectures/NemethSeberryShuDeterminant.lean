import Conjectures.NemethSeberryShuFourierSpectral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-! Finite Fourier factorization of the determinant in the permanent approximation. -/

open Finset
open scoped ComplexConjugate Matrix

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- The binary circulant divided by its row sum, over the reals. -/
def normalizedCirculant (S : Finset (ZMod p)) : Matrix (ZMod p) (ZMod p) ℝ :=
  (S.card : ℝ)⁻¹ • (binaryCirculant S).map (Nat.cast : ℕ → ℝ)

/-- The normalized circulant centered at the all-ones matrix divided by its order. -/
def centeredCirculant (S : Finset (ZMod p)) : Matrix (ZMod p) (ZMod p) ℝ :=
  normalizedCirculant S - Matrix.of (fun _ _ => (p : ℝ)⁻¹)

omit [NeZero p] in
private theorem normalizedCirculant_apply (S : Finset (ZMod p)) (i j : ZMod p) :
    normalizedCirculant S i j = if j - i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  simp [normalizedCirculant, binaryCirculant, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, mul_ite]

/-- The normalized binary circulant is doubly stochastic for every nonempty support. -/
theorem normalizedCirculant_doublyStochastic (S : Finset (ZMod p)) (hS : S.Nonempty) :
    normalizedCirculant S ∈ doublyStochastic ℝ (ZMod p) := by
  let f (i : ZMod p) := if i ∈ S then (S.card : ℝ)⁻¹ else 0
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
  have hsum : (∑ i, f i) = 1 := by
    simp [f, sum_ite_mem, nsmul_eq_mul, hcard]
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · rw [normalizedCirculant_apply]
    split <;> positivity
  · simp only [normalizedCirculant_apply]
    exact (Equiv.sum_comp (Equiv.subRight i) f).trans hsum
  · simp only [normalizedCirculant_apply]
    exact (Equiv.sum_comp (Equiv.subLeft j) f).trans hsum

/-- The centered entries satisfy the uniform entry bound used by the permanent estimate. -/
theorem centeredCirculant_entry_bound (S : Finset (ZMod p))
    (hdense : (p : ℝ) ≤ 3 * S.card) (i j : ZMod p) :
    |centeredCirculant S i j| ≤ 2 / (p : ℝ) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hk : 0 < (S.card : ℝ) := by linarith
  have hle : (S.card : ℝ)⁻¹ ≤ 3 / (p : ℝ) := by
    rw [← one_div]
    exact (div_le_div_iff₀ hk hp).2 (by linarith)
  have hp0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp.le
  have hk0 : 0 ≤ (S.card : ℝ)⁻¹ := inv_nonneg.mpr hk.le
  simp only [centeredCirculant, Matrix.sub_apply, normalizedCirculant_apply, Matrix.of_apply]
  apply abs_le.mpr
  rw [div_eq_mul_inv] at hle ⊢
  split <;> constructor <;> linarith

/-- The Fourier eigenvalue of the centered normalized circulant. -/
def centeredFourier (S : Finset (ZMod p)) (l : ZMod p) : ℂ :=
  if l = 0 then 0 else (S.card : ℂ)⁻¹ * supportFourier S l

private def fourierMatrix (p : ℕ) [NeZero p] : Matrix (ZMod p) (ZMod p) ℂ :=
  fun i l => ZMod.stdAddChar (l * i)

private theorem fourierMatrix_gram :
    (fourierMatrix p)ᴴ * fourierMatrix p = (p : ℂ) • 1 := by
  ext l l'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix,
    Matrix.smul_apply, smul_eq_mul, RCLike.star_def]
  simp_rw [mul_comm (conj (ZMod.stdAddChar (l * _))), mul_comm l, mul_comm l']
  rw [character_orthogonality]
  by_cases h : l = l'
  · subst l'
    simp
  · simp [h, Ne.symm h]

private theorem centeredCirculant_eigenvector (S : Finset (ZMod p)) (hS : S.Nonempty)
    (l : ZMod p) :
    ((centeredCirculant S).map Complex.ofRealHom).mulVec
      (fun i => ZMod.stdAddChar (l * i)) =
      centeredFourier S l • (fun i => ZMod.stdAddChar (l * i)) := by
  let C := (binaryCirculant S).map (Nat.cast : ℕ → ℂ)
  let J : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of (fun _ _ => (p : ℂ)⁻¹)
  have hmap : (centeredCirculant S).map Complex.ofRealHom = (S.card : ℂ)⁻¹ • C - J := by
    ext i j
    simp [centeredCirculant, normalizedCirculant, C, J, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, binaryCirculant_mulVec_character]
  have hJ (i : ZMod p) : (J.mulVec (fun i => ZMod.stdAddChar (l * i))) i =
      (p : ℂ)⁻¹ * (if l = 0 then (p : ℂ) else 0) := by
    change (∑ i : ZMod p, (p : ℂ)⁻¹ * ZMod.stdAddChar (l * i)) = _
    rw [← Finset.mul_sum, standardCharacter_sum]
  funext i
  rw [Pi.sub_apply, hJ]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold centeredFourier
  split_ifs with h
  · subst l
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have hk : (S.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
    simp [supportFourier, AddChar.map_zero_eq_one, hp, hk]
  · simp
    ring

/-- The actual real Gram determinant is the product of the squared-modulus
Fourier factors. No asymptotic approximation is used in this identity. -/
theorem centeredCirculant_det (S : Finset (ZMod p)) (hS : S.Nonempty) :
    (1 - (centeredCirculant S)ᵀ * centeredCirculant S).det =
      ∏ l : ZMod p, (1 - ‖centeredFourier S l‖ ^ 2) := by
  let F := fourierMatrix p
  let A := (centeredCirculant S).map Complex.ofRealHom
  let D := Matrix.diagonal (centeredFourier S)
  have hgram : Fᴴ * F = (p : ℂ) • 1 := fourierMatrix_gram
  have hAF : A * F = F * D := by
    ext i l
    rw [Matrix.mul_diagonal]
    exact (congrFun (centeredCirculant_eigenvector S hS l) i).trans (mul_comm ..)
  have hFA : Fᴴ * Aᴴ = Dᴴ * Fᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hAF
  have hprod : Fᴴ * (1 - Aᴴ * A) * F = (p : ℂ) • (1 - Dᴴ * D) := by
    calc
      _ = Fᴴ * F - (Fᴴ * Aᴴ) * (A * F) := by noncomm_ring
      _ = Fᴴ * F - Dᴴ * (Fᴴ * F) * D := by
        rw [hAF, hFA]
        noncomm_ring
      _ = _ := by
        rw [hgram, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub]
  have hp : (p : ℂ) ^ Fintype.card (ZMod p) ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne p)
  have hdet := congrArg Matrix.det hprod
  have hg := congrArg Matrix.det hgram
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hg hdet
  have hd : (1 - Aᴴ * A).det = (1 - Dᴴ * D).det := by
    rw [show Fᴴ.det * (1 - Aᴴ * A).det * F.det =
      Fᴴ.det * F.det * (1 - Aᴴ * A).det by ring, hg] at hdet
    exact mul_left_cancel₀ hp hdet
  have hdiag : 1 - Dᴴ * D =
      Matrix.diagonal (fun l => (1 - ‖centeredFourier S l‖ ^ 2 : ℝ) : ZMod p → ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simpa [D, Matrix.conjTranspose_apply, Matrix.mul_diagonal, RCLike.star_def, mul_comm]
        using congrArg ((1 : ℂ) - ·) (RCLike.mul_conj (centeredFourier S i))
    · simp [D, h]
  apply Complex.ofReal_injective
  have hmap : (1 - (centeredCirculant S)ᵀ * centeredCirculant S).map Complex.ofRealHom =
      1 - Aᴴ * A := by
    have hA : ((centeredCirculant S)ᵀ).map Complex.ofRealHom = Aᴴ := by
      ext i j
      simp [A, Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        RCLike.star_def]
    have hM := Matrix.map_mul (f := Complex.ofRealHom)
      (L := (centeredCirculant S)ᵀ) (M := centeredCirculant S)
    ext i j
    have hM' := congrArg (fun M : Matrix (ZMod p) (ZMod p) ℂ => M i j) hM
    change Complex.ofRealHom (((centeredCirculant S)ᵀ * centeredCirculant S) i j) = _ at hM'
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub, hM', hA, Matrix.sub_apply]
    by_cases h : i = j
    · subst j
      simp [A]
    · simp [A, h]
  change Complex.ofRealHom ((1 - (centeredCirculant S)ᵀ * centeredCirculant S).det) =
    Complex.ofRealHom _
  rw [Complex.ofRealHom.map_det]
  change ((1 - (centeredCirculant S)ᵀ * centeredCirculant S).map Complex.ofRealHom).det = _
  rw [hmap, hd, hdiag, Matrix.det_diagonal, map_prod]
  rfl

end

end NemethSeberryShu
