import Conjectures.SymmetricPowersFixedDegree.Spectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Diagonalizability and minimal polynomials

* `aeval_eq_zero_of_dvd_pow`: if the characteristic polynomial of a symmetric integer matrix
  `A` divides a power of `g`, then `g(A) = 0`.  In particular a
  realizing matrix of `∏ q_j ^ (a_j m)` is annihilated by `∏ q_j` (the upper bound in PROOF.md §1;
  equality is `minpoly_eq_of_squarefree` in `LowDegree`).
* `realizable_iff_minpoly`: for a monic `f` irreducible over `ℚ`, `f` is the minimal polynomial
  of a symmetric integer matrix iff some positive power of `f` is a characteristic polynomial of
  one (PRIOR-ART.md).
-/

namespace SymmetricPowersFixedDegree

open Polynomial Matrix

variable {n : ℕ}

/-- A symmetric integer matrix with zero square is zero. -/
theorem symm_eq_zero_of_mul_self {S : Matrix (Fin n) (Fin n) ℤ} (hS : S.IsSymm)
    (h : S * S = 0) : S = 0 := by
  ext i j
  have h1 : (S * S) i i = ∑ k, S i k ^ 2 := by
    rw [mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS.apply i k]; ring
  rw [h, Matrix.zero_apply] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (S i k))).mp h1.symm j
    (Finset.mem_univ j)
  simpa using h2

/-- A nilpotent symmetric integer matrix is zero. -/
theorem symm_eq_zero_of_pow {S : Matrix (Fin n) (Fin n) ℤ} (hS : S.IsSymm) {k : ℕ}
    (h : S ^ k = 0) : S = 0 := by
  have key : ∀ j : ℕ, S ^ (2 ^ j) = 0 → S = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      refine ih (symm_eq_zero_of_mul_self (hS.pow _) ?_)
      rw [← pow_add, ← two_mul, ← pow_succ']; exact hj
  exact key k (pow_eq_zero_of_le (Nat.lt_two_pow_self).le h)

/-- Polynomials in a symmetric matrix are symmetric. -/
theorem isSymm_aeval {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) (g : ℤ[X]) :
    (aeval A g).IsSymm := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k a =>
    rw [aeval_monomial, algebraMap_eq_diagonal]
    unfold Matrix.IsSymm
    rw [transpose_mul, (hA.pow k).eq, (isSymm_diagonal _).eq]
    rw [← algebraMap_eq_diagonal]
    exact (Algebra.commutes _ _).symm

/-- If the characteristic polynomial of a symmetric integer matrix divides a power of `g`, then
`g(A) = 0`. -/
theorem aeval_eq_zero_of_dvd_pow {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) {g : ℤ[X]}
    {k : ℕ} (h : A.charpoly ∣ g ^ k) : aeval A g = 0 := by
  refine symm_eq_zero_of_pow (isSymm_aeval hA g) (k := k) ?_
  obtain ⟨q, hq⟩ := h
  rw [← map_pow, hq, map_mul, aeval_self_charpoly, zero_mul]

/-- A realizing matrix of `f ^ m` is annihilated by `f`. -/
theorem aeval_eq_zero_of_charpoly {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm) {f : ℤ[X]}
    {m : ℕ} (h : A.charpoly = f ^ m) : aeval A f = 0 :=
  aeval_eq_zero_of_dvd_pow hA (k := m) (by rw [h])

theorem aeval_mapMatrix {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (A.map (algebraMap R S)) p = (aeval A p).map (algebraMap R S) := by
  have := Polynomial.aeval_algHom_apply
    ((Algebra.ofId R S).mapMatrix : Matrix (Fin n) (Fin n) R →ₐ[R] Matrix (Fin n) (Fin n) S) A p
  exact this

/-- Eigenvectors: `g(M) v = g(μ) v` when `M v = μ v`. -/
theorem aeval_mulVec_of_eigen {K : Type*} [Field K] {M : Matrix (Fin n) (Fin n) K} {μ : K}
    {v : Fin n → K} (hv : M *ᵥ v = μ • v) (p : K[X]) : aeval M p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add p q hp hq => simp [add_mulVec, hp, hq, add_smul]
  | monomial k a hk =>
    have : aeval M (C a * X ^ (k + 1)) = aeval M (C a * X ^ k) * M := by
      simp [pow_succ, mul_assoc]
    rw [this, ← mulVec_mulVec, hv, mulVec_smul, hk, smul_smul]
    congr 1
    simp [pow_succ]; ring

/-- **Minimal polynomial formulation.**  For a monic integer polynomial `f` irreducible over
`ℚ`, some positive power of `f` is the characteristic polynomial of a symmetric integer matrix
iff `f` is the minimal polynomial (over `ℚ`) of a symmetric integer matrix. -/
theorem realizable_iff_minpoly {f : ℤ[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) :
    Realizable f ↔ ∃ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℤ,
      A.IsSymm ∧ minpoly ℚ (A.map (algebraMap ℤ ℚ)) = f.map (algebraMap ℤ ℚ) := by
  constructor
  · rintro ⟨m, hm, n, A, hA, hc⟩
    refine ⟨n, A, hA, ?_⟩
    have hdeg : 0 < f.natDegree := by
      have := hirr.natDegree_pos
      rwa [hf.natDegree_map] at this
    have hn : 0 < n := by rw [order_eq hf hc]; positivity
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (hf.map _)).symm
    rw [aeval_map_algebraMap, aeval_mapMatrix, aeval_eq_zero_of_charpoly hA hc, Matrix.map_zero]
    simp
  · rintro ⟨n, A, hA, hmin⟩
    set F := f.map (algebraMap ℤ ℚ)
    set A' := A.map (algebraMap ℤ ℚ)
    have hχ : A'.charpoly = A.charpoly.map (algebraMap ℤ ℚ) := charpoly_map _ _
    obtain ⟨k, g, hnd, hdec⟩ :=
      WfDvdMonoid.max_power_factor (charpoly_monic A').ne_zero hirr
    -- `F (A') = 0`
    have hFA : aeval A' F = 0 := by rw [← hmin]; exact minpoly.aeval ℚ A'
    -- `g` is a unit
    have hg : IsUnit g := by
      by_contra hgu
      have hg0 : g ≠ 0 := by
        rintro rfl; rw [mul_zero] at hdec; exact (charpoly_monic A').ne_zero hdec
      have hdeg : 0 < (g.map (algebraMap ℚ ℂ)).degree := by
        rw [degree_map]
        rcases (degree_pos_of_ne_zero_of_nonunit hg0 hgu) with h
        exact h
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg
      -- `z` is an eigenvalue of the complex Hermitian matrix
      have hH := isHermitian_map (𝕜 := ℂ) hA
      have hzχ : eval z ((A.map (algebraMap ℤ ℂ)).charpoly) = 0 := by
        have e1 : (A.map (algebraMap ℤ ℂ)).charpoly = A'.charpoly.map (algebraMap ℚ ℂ) := by
          rw [hχ, Polynomial.map_map, charpoly_map]; congr 1
        rw [e1, hdec, Polynomial.map_mul, eval_mul, IsRoot.def.mp hz, mul_zero]
      rw [hH.charpoly_eq, eval_prod] at hzχ
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hzχ
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      -- `F z = 0`
      have hv := hH.mulVec_eigenvectorBasis i
      have hFz : eval z (F.map (algebraMap ℚ ℂ)) = 0 := by
        have e2 : aeval (A.map (algebraMap ℤ ℂ)) (F.map (algebraMap ℚ ℂ)) = 0 := by
          have e3 : A.map (algebraMap ℤ ℂ) = A'.map (algebraMap ℚ ℂ) := by
            ext a b; simp [A']
          rw [aeval_map_algebraMap, e3, aeval_mapMatrix, hFA]; simp
        have e4 := aeval_mulVec_of_eigen (M := A.map (algebraMap ℤ ℂ))
          (v := ⇑(hH.eigenvectorBasis i)) (μ := (hH.eigenvalues i : ℂ))
          (by rw [hv, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl)
          (F.map (algebraMap ℚ ℂ))
        rw [e2, zero_mulVec] at e4
        have hne : (⇑(hH.eigenvectorBasis i) : Fin n → ℂ) ≠ 0 := by
          have := hH.eigenvectorBasis.orthonormal.ne_zero i
          intro h0; apply this; ext j; simpa using congrFun h0 j
        rw [hi]
        by_contra hc
        exact hne (smul_eq_zero.mp e4.symm |>.resolve_left hc)
      -- coprimality gives a contradiction
      obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).mpr hnd
      have := congrArg (fun p ↦ eval z (p.map (algebraMap ℚ ℂ))) hab
      simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hFz,
        IsRoot.def.mp hz, mul_zero, zero_add, Polynomial.map_one, eval_one] at this
      exact zero_ne_one this
    -- conclude `charpoly A = f ^ k`
    have hassoc : Associated (F ^ k) A'.charpoly := by
      obtain ⟨u, hu⟩ := hg
      exact ⟨u, by rw [hdec, hu]⟩
    have heq := eq_of_monic_of_associated ((hf.map _).pow k) (charpoly_monic A') hassoc
    have hk : 1 ≤ k := by
      by_contra hk0
      have hk0 : k = 0 := by omega
      have hdvd : F ∣ A'.charpoly := hmin ▸ minpoly_dvd_charpoly A'
      rw [hdec, hk0, pow_zero, one_mul] at hdvd
      exact hnd hdvd
    refine ⟨k, hk, n, A, hA, ?_⟩
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [← hχ, ← heq, Polynomial.map_pow]

end SymmetricPowersFixedDegree
