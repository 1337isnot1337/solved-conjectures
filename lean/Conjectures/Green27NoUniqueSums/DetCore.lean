import Conjectures.DiscriminantsAndCapacity.Determinant
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# The common determinant argument

All three determinant statements of Section 1 of the written proof (the bound `p ≤ 4^n`, the
rectangle fact and the determinant test) have the same core.  An integer matrix `M` whose only
rational kernel vector is `0`, but which has a nonzero kernel vector modulo `p`, has a square
row-submatrix with nonzero determinant divisible by `p`.  Hadamard's inequality
(`DiscriminantsAndCapacity.norm_det_sq_le`), applied after dividing column `j` by `w j > 0`, then
bounds `p`.
-/

open Matrix Finset

namespace Green27NoUniqueSums

/-- An integer matrix with trivial rational kernel has a square row-submatrix with nonzero
determinant. -/
theorem exists_rows_det_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℤ) (hQ : ∀ x : κ → ℚ, (M.map (Int.cast : ℤ → ℚ)) *ᵥ x = 0 → x = 0) :
    ∃ r : κ → ι, (M.submatrix r id).det ≠ 0 := by
  classical
  set MQ := M.map (Int.cast : ℤ → ℚ) with hMQ
  have hinj : Function.Injective MQ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hQ x (by simpa using hx)
  have hrank : MQ.rank = Fintype.card κ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have hspan : Submodule.span ℚ (Set.range MQ.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fintype_fun_eq_card]
  obtain ⟨κ', a, ha, hsp, hli⟩ := exists_linearIndependent' ℚ MQ.row
  have : Finite κ' := Finite.of_injective a ha
  let := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hsp, hspan, finrank_top,
      Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ?_⟩
  have hli2 : LinearIndependent ℚ ((M.submatrix (a ∘ e) id).map (Int.cast : ℤ → ℚ)).row := by
    have : ((M.submatrix (a ∘ e) id).map (Int.cast : ℤ → ℚ)).row = (MQ.row ∘ a) ∘ e := by
      ext i j; rfl
    rw [this]; exact hli.comp e e.injective
  have hu := (Matrix.linearIndependent_row_iff_isUnit).1 hli2
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  intro h
  apply hdet
  have := (Int.castRingHom ℚ).map_det (M.submatrix (a ∘ e) id)
  rw [h, map_zero] at this
  exact this.symm

/-- **The determinant core.**  Let `M` be an integer matrix whose only rational kernel vector is
`0`, with a nonzero kernel vector modulo the prime `p`.  If, after dividing column `j` by
`w j > 0`, every row has squared Euclidean norm at most `B`, then
`p ^ 2 ≤ B ^ (number of columns) * (∏ j, w j) ^ 2`. -/
theorem prime_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hQ : ∀ x : κ → ℚ, (M.map (Int.cast : ℤ → ℚ)) *ᵥ x = 0 → x = 0)
    (v : κ → ZMod p) (hv0 : v ≠ 0) (hv : (M.map (Int.cast : ℤ → ZMod p)) *ᵥ v = 0)
    (w : κ → ℝ) (hw : ∀ j, 0 < w j) (B : ℝ)
    (hB : ∀ i, ∑ j, ((M i j : ℝ) / w j) ^ 2 ≤ B) :
    (p : ℝ) ^ 2 ≤ B ^ Fintype.card κ * (∏ j, w j) ^ 2 := by
  classical
  obtain ⟨r, hr⟩ := exists_rows_det_ne_zero M hQ
  set N := M.submatrix r id with hN
  -- `p` divides the determinant
  have hdvd : (p : ℤ) ∣ N.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := (Int.castRingHom (ZMod p)).map_det N
    simp only [eq_intCast] at h1
    rw [h1]
    apply (Matrix.exists_mulVec_eq_zero_iff).1
    refine ⟨v, hv0, ?_⟩
    ext k
    have := congrFun hv (r k)
    simpa [Matrix.mulVec, dotProduct, hN] using this
  have hple : (p : ℝ) ≤ |(N.det : ℝ)| := by
    have h2 : p ∣ N.det.natAbs := Int.natCast_dvd.1 hdvd
    have h3 : p ≤ N.det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hr) h2
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h3
  -- Hadamard for the scaled matrix
  set Aℂ : Matrix κ κ ℂ := fun i j => (((N i j : ℝ) / w j : ℝ) : ℂ) with hA
  have hAeq : Aℂ = N.map (Int.cast : ℤ → ℂ) * diagonal (fun j => (((w j)⁻¹ : ℝ) : ℂ)) := by
    ext i j
    simp [hA, Matrix.mul_diagonal, div_eq_mul_inv]
  have hdetA : Aℂ.det = (N.det : ℂ) * ∏ j, (((w j)⁻¹ : ℝ) : ℂ) := by
    rw [hAeq, det_mul, det_diagonal]
    congr 1
    have := (Int.castRingHom ℂ).map_det N
    simpa using this.symm
  have hnorm : ‖Aℂ.det‖ = |(N.det : ℝ)| / ∏ j, w j := by
    rw [hdetA, norm_mul, norm_prod]
    have : (N.det : ℂ) = ((N.det : ℝ) : ℂ) := by simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← prod_inv_distrib]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hw j))]
  have hH := DiscriminantsAndCapacity.norm_det_sq_le Aℂ
  have hrow : ∀ i, ∑ j, ‖Aℂ i j‖ ^ 2 ≤ B := by
    intro i
    have := hB (r i)
    refine le_of_eq_of_le ?_ this
    refine sum_congr rfl fun j _ => ?_
    simp only [hA, Complex.norm_real, Real.norm_eq_abs, sq_abs, hN, submatrix_apply, id]
  have hprod : ∏ i, ∑ j, ‖Aℂ i j‖ ^ 2 ≤ B ^ Fintype.card κ := by
    calc ∏ i, ∑ j, ‖Aℂ i j‖ ^ 2 ≤ ∏ _i : κ, B :=
          Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => by positivity) fun i _ => hrow i
      _ = B ^ Fintype.card κ := by rw [prod_const, card_univ]
  have hwpos : 0 < ∏ j, w j := prod_pos fun j _ => hw j
  rw [hnorm, div_pow] at hH
  have key : |(N.det : ℝ)| ^ 2 ≤ B ^ Fintype.card κ * (∏ j, w j) ^ 2 := by
    have := (div_le_iff₀ (by positivity)).1 (hH.trans hprod)
    linarith
  calc (p : ℝ) ^ 2 ≤ |(N.det : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) hple 2
    _ ≤ _ := key

end Green27NoUniqueSums
