import Conjectures.SymmetricPowersFixedDegree.Search
import Conjectures.SymmetricPowersFixedDegree.MinPoly
import Conjectures.SymmetricPowersFixedDegree.Hyperbolic
import Mathlib.NumberTheory.SumFourSquares

/-!
# Explicit exponent bounds in degrees one and two; minimal polynomials

`HasExponentBound 1 1` and `HasExponentBound 2 4`.  A monic integer quadratic is realizable iff
its discriminant is nonnegative, and then its fourth power is realized by a symmetric matrix of
order eight, built from Lagrange's four-square theorem.

`minpoly_eq_of_squarefree`: the minimal polynomial of a realizing matrix of `∏ q_j ^ (a_j m)` is
`∏ q_j` (PROOF.md, §1).
-/

namespace SymmetricPowersFixedDegree

open Polynomial Matrix

/-- Degree one: a monic linear polynomial is itself a symmetric characteristic polynomial. -/
theorem hasExponentBound_one : HasExponentBound 1 1 := by
  intro f hf hd _
  refine ⟨1, le_rfl, le_rfl, 1, !![-f.coeff 0], ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · rw [pow_one, hf.eq_X_add_C hd, charpoly, det_fin_one]
    simp

theorem quatMat_mul_transpose {R : Type*} [CommRing R] (a b c d : R) :
    quatMat a b c d * (quatMat a b c d)ᵀ = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix _ _ R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- If `M Mᵀ = N`, the block matrix `[[c, M], [Mᵀ, e]]` has characteristic polynomial
`((X - c) (X - e) - N) ^ n`. -/
theorem charpoly_fromBlocks_scalar {n : Type*} [Fintype n] [DecidableEq n] (c e N : ℤ)
    {M : Matrix n n ℤ} (hM : M * Mᵀ = N • (1 : Matrix n n ℤ)) :
    (fromBlocks (c • 1) M Mᵀ (e • 1)).charpoly =
      ((X - C c) * (X - C e) - C N) ^ Fintype.card n := by
  have hsc : ∀ r : ℤ, (r • (1 : Matrix n n ℤ)).charmatrix = (X - C r) • 1 := by
    intro r
    ext1 i j
    rw [charmatrix_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply,
      diagonal_apply]
    split_ifs <;> simp
  have hMC : M.map C * (M.map C)ᵀ = C N • (1 : Matrix n n ℤ[X]) := by
    rw [← transpose_map, ← Matrix.map_mul, hM]
    ext1 i j
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have hsd : ∀ q : ℤ[X], (q • (1 : Matrix n n ℤ[X])).det = q ^ Fintype.card n := by
    intro q; rw [det_smul, det_one, mul_one]
  have hprod : (fromBlocks (c • 1) M Mᵀ (e • 1)).charmatrix *
      fromBlocks ((X - C e) • 1) 0 ((M.map C)ᵀ) 1 =
      fromBlocks (((X - C c) * (X - C e) - C N) • (1 : Matrix n n ℤ[X]))
        (-(M.map C)) 0 ((X - C e) • 1) := by
    rw [charmatrix_fromBlocks, hsc, hsc, transpose_map, fromBlocks_multiply]
    congr 1
    · rw [Matrix.neg_mul, hMC, smul_mul_smul_comm, Matrix.one_mul, sub_smul _ (C _),
        ← sub_eq_add_neg]
    · simp
    · simp
    · simp
  have hdet := congrArg det hprod
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, hsd, hsd, det_one, mul_one] at hdet
  exact mul_right_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero e)) hdet

/-- `((X - c) (X - e) - N) ^ 4` is symmetrically realized for every `N ≥ 0`. -/
theorem isSymmCharpoly_quadratic (c e : ℤ) (N : ℕ) :
    IsSymmCharpoly (((X - C c) * (X - C e) - C (N : ℤ)) ^ 4) := by
  obtain ⟨x, y, z, w, h⟩ := Nat.sum_four_squares N
  have hM : quatMat (x : ℤ) y z w * (quatMat (x : ℤ) y z w)ᵀ =
      (N : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [quatMat_mul_transpose, ← h]; push_cast; rfl
  generalize quatMat (x : ℤ) y z w = M at hM
  let A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ := fromBlocks (c • 1) M Mᵀ (e • 1)
  have hA : A.IsSymm :=
    Matrix.IsSymm.fromBlocks (isSymm_one.smul c) rfl (isSymm_one.smul e)
  refine ⟨4 + 4, reindex finSumFinEquiv finSumFinEquiv A, hA.submatrix _, ?_⟩
  rw [charpoly_reindex, charpoly_fromBlocks_scalar c e N hM, Fintype.card_fin]

/-- A monic integer quadratic with nonnegative discriminant has a realization of `f ^ 4`. -/
theorem isSymmCharpoly_pow_four_of_disc {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = 2)
    (h : 0 ≤ f.coeff 1 ^ 2 - 4 * f.coeff 0) : IsSymmCharpoly (f ^ 4) := by
  have hfe : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hd]
    have h2 : f.coeff 2 = 1 := by rw [← hd]; exact hf
    simp [Finset.sum_range_succ, h2]; ring
  generalize f.coeff 1 = b at *
  generalize f.coeff 0 = a at *
  obtain ⟨c, e, N, h1, h2⟩ : ∃ c e : ℤ, ∃ N : ℕ, c + e = -b ∧ c * e - N = a := by
    refine ⟨-b / 2, -b - -b / 2, (-b / 2 * (-b - -b / 2) - a).toNat, by ring, ?_⟩
    rw [Int.toNat_of_nonneg]
    · ring
    · have h3 := Int.emod_add_mul_ediv (-b) 2
      have h4 : 4 * (-b / 2 * (-b - -b / 2) - a) = b ^ 2 - 4 * a - (-b % 2) ^ 2 := by
        rw [show -b % 2 = -b - 2 * (-b / 2) by linarith]; ring
      rcases Int.emod_two_eq_zero_or_one (-b) with h0 | h0 <;> rw [h0] at h4 <;> omega
  have : f = (X - C c) * (X - C e) - C (N : ℤ) := by
    rw [hfe, ← h2, ← neg_neg b, ← h1]
    simp only [C_neg, C_add, C_sub, C_mul]
    ring
  rw [this]
  exact isSymmCharpoly_quadratic c e N

/-- A monic integer quadratic is realizable iff its discriminant is nonnegative. -/
theorem realizable_quadratic_iff {f : ℤ[X]} (hf : f.Monic) (hd : f.natDegree = 2) :
    Realizable f ↔ 0 ≤ f.coeff 1 ^ 2 - 4 * f.coeff 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨4, by norm_num, isSymmCharpoly_pow_four_of_disc hf hd h⟩⟩
  have hdeg : 0 < (f.map (algebraMap ℤ ℂ)).degree := by
    rw [← natDegree_pos_iff_degree_pos, hf.natDegree_map, hd]; norm_num
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  have hz' : aeval z f = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hz
  have him := realizable_roots_real h z hz'
  have h2 : f.coeff 2 = 1 := by rw [← hd]; exact hf
  rw [aeval_eq_sum_range, hd] at hz'
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, z = r := ⟨z.re, Complex.ext rfl (by simpa using him)⟩
  have hr : (f.coeff 0 : ℝ) + f.coeff 1 * r + r ^ 2 = 0 := by
    have : ((f.coeff 0 : ℝ) + f.coeff 1 * r + r ^ 2 : ℂ) = 0 := by
      simpa [Finset.sum_range_succ, h2] using hz'
    exact_mod_cast this
  have : (0 : ℝ) ≤ f.coeff 1 ^ 2 - 4 * f.coeff 0 := by nlinarith [sq_nonneg (2 * r + f.coeff 1)]
  exact_mod_cast this

/-- Degree two: the least realizing exponent is at most four. -/
theorem hasExponentBound_two : HasExponentBound 2 4 := fun _ hf hd h ↦
  ⟨4, by norm_num, le_rfl,
    isSymmCharpoly_pow_four_of_disc hf hd ((realizable_quadratic_iff hf hd).mp h)⟩

/-- **The minimal polynomial of a realizing matrix** (PROOF.md §1).  If `g` is monic and
squarefree over `ℚ`, and the characteristic polynomial of a symmetric integer matrix `A` is
divisible by `g` and divides a power of `g`, then `g` is the minimal polynomial of `A` over `ℚ`.
With `g = ∏ q_j` this applies to `∏ q_j ^ (a_j m)`. -/
theorem minpoly_eq_of_squarefree {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm)
    {g : ℤ[X]} (hg : g.Monic) (hsq : Squarefree (g.map (algebraMap ℤ ℚ))) {k : ℕ}
    (h1 : g ∣ A.charpoly) (h2 : A.charpoly ∣ g ^ k) :
    minpoly ℚ (A.map (algebraMap ℤ ℚ)) = g.map (algebraMap ℤ ℚ) := by
  set A' := A.map (algebraMap ℤ ℚ)
  have hint : IsIntegral ℚ A' := Matrix.isIntegral A'
  have hup : minpoly ℚ A' ∣ g.map (algebraMap ℤ ℚ) := by
    refine minpoly.dvd ℚ A' ?_
    rw [aeval_map_algebraMap, aeval_mapMatrix, aeval_eq_zero_of_dvd_pow hA h2]
    simp
  obtain ⟨h, hh⟩ := hup
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [mul_zero] at hh; exact (hg.map (algebraMap ℤ ℚ)).ne_zero hh
  have hu : IsUnit h := by
    by_contra hnu
    have hdeg : 0 < (h.map (algebraMap ℚ ℂ)).degree := by
      rw [degree_map]; exact degree_pos_of_ne_zero_of_nonunit hh0 hnu
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg
    -- `z` is an eigenvalue of `A`, hence a root of the minimal polynomial
    have hzg : (g.map (algebraMap ℤ ℂ)).eval z = 0 := by
      rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← Polynomial.map_map, hh, Polynomial.map_mul,
        eval_mul, IsRoot.def.mp hz, mul_zero]
    have hzχ : (A'.map (algebraMap ℚ ℂ)).charpoly.eval z = 0 := by
      obtain ⟨q, hq⟩ := h1
      rw [charpoly_map, charpoly_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, hq,
        Polynomial.map_mul, eval_mul, hzg, zero_mul]
    rw [eval_charpoly] at hzχ
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hzχ
    have hv' : A'.map (algebraMap ℚ ℂ) *ᵥ v = z • v := by
      rw [sub_mulVec, sub_eq_zero] at hv
      rw [← hv, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
    have hzP : ((minpoly ℚ A').map (algebraMap ℚ ℂ)).eval z = 0 := by
      have e := aeval_mulVec_of_eigen hv' ((minpoly ℚ A').map (algebraMap ℚ ℂ))
      rw [aeval_map_algebraMap, aeval_mapMatrix, minpoly.aeval, Matrix.map_zero _ (map_zero _),
        zero_mulVec] at e
      exact (smul_eq_zero.mp e.symm).resolve_right hv0
    have hcop : IsCoprime (minpoly ℚ A') h :=
      isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp (hh ▸ hsq)).1
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (fun p ↦ eval z (p.map (algebraMap ℚ ℂ))) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hzP,
      IsRoot.def.mp hz, mul_zero, zero_add, Polynomial.map_one, eval_one] at this
    exact zero_ne_one this
  obtain ⟨u, rfl⟩ := hu
  exact eq_of_monic_of_associated (minpoly.monic hint) (hg.map _) ⟨u, hh.symm⟩

end SymmetricPowersFixedDegree
