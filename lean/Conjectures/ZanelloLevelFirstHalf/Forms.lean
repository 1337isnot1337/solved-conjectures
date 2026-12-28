import Conjectures.ZanelloLevelFirstHalf.Pairing
import Conjectures.ZanelloLevelInterval.BaseChange
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Forms and their divisors

Divisors of nonzero forms are forms. A form in three variables that takes the value one at
`(1, 0, 0)` is monic as a polynomial in the first variable.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol pol_eq_span)

variable {K : Type*} [Field K] {σ : Type*}

/-- The homomorphism that multiplies each variable by a new variable. -/
noncomputable def scale : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

theorem scale_of_mem {n : ℕ} {f : MvPolynomial σ K} (hf : f ∈ Pol σ K n) :
    scale f = Polynomial.monomial n f := by
  have h : Pol σ K n ≤ LinearMap.eqLocus scale.toLinearMap
      ((Polynomial.monomial n).restrictScalars K) := by
    rw [pol_eq_span, span_le]
    rintro _ ⟨⟨d, rfl⟩, rfl⟩
    change scale (monomial d (1 : K)) = Polynomial.monomial d.degree (monomial d 1)
    rw [scale, aeval_monomial, map_one, one_mul, monomial_eq, C_1, one_mul, Finsupp.prod,
      Finsupp.prod, ← Polynomial.C_mul_X_pow_eq_monomial, Finsupp.degree_apply,
      ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_pow, map_pow]
  exact h hf

theorem scale_eval_one (f : MvPolynomial σ K) : (scale f).eval 1 = f := by
  have h : (Polynomial.evalRingHom (1 : MvPolynomial σ K)).comp
      (scale (K := K) (σ := σ)).toRingHom = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · change (scale (C c)).eval 1 = C c
      rw [← algebraMap_eq, AlgHom.commutes]
      simp [Polynomial.algebraMap_apply]
    · change (scale (X i)).eval 1 = X i
      simp [scale]
  exact RingHom.congr_fun h f

theorem coeff_scale (f : MvPolynomial σ K) (n : ℕ) : (scale f).coeff n ∈ Pol σ K n := by
  classical
  rw [← sum_homogeneousComponent f, map_sum, Polynomial.finsetSum_coeff]
  refine sum_mem fun j _ => ?_
  rw [scale_of_mem (homogeneousComponent_isHomogeneous j f), Polynomial.coeff_monomial]
  split_ifs with h
  · rw [← h]
    exact homogeneousComponent_isHomogeneous j f
  · exact zero_mem _

/-- A divisor of a nonzero form is a form. -/
theorem exists_mem_pol_of_dvd {n : ℕ} {p f : MvPolynomial σ K} (hf : f ∈ Pol σ K n) (h0 : f ≠ 0)
    (h : p ∣ f) : ∃ a, p ∈ Pol σ K a := by
  obtain ⟨r, rfl⟩ := h
  have hp : scale p ≠ 0 := fun h => h0 (by
    rw [← scale_eval_one p, h, Polynomial.eval_zero, zero_mul])
  have hr : scale r ≠ 0 := fun h => h0 (by
    rw [← scale_eval_one r, h, Polynomial.eval_zero, mul_zero])
  have h1 := scale_of_mem hf
  rw [map_mul] at h1
  have h2 := congrArg Polynomial.natDegree h1
  have h3 := congrArg Polynomial.natTrailingDegree h1
  rw [Polynomial.natDegree_mul hp hr, Polynomial.natDegree_monomial_eq _ h0] at h2
  rw [Polynomial.natTrailingDegree_mul hp hr, Polynomial.natTrailingDegree_monomial h0] at h3
  have h4 := (scale p).natTrailingDegree_le_natDegree
  have h5 := (scale r).natTrailingDegree_le_natDegree
  have h6 : scale p = Polynomial.monomial (scale p).natDegree
      ((scale p).coeff (scale p).natDegree) := by
    ext1 m
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · rcases lt_or_gt_of_ne h with h | h
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt h
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  refine ⟨(scale p).natDegree, ?_⟩
  have h7 := scale_eval_one p
  rw [h6, Polynomial.eval_monomial, one_pow, mul_one] at h7
  have h8 := coeff_scale p (scale p).natDegree
  rwa [h7] at h8

/-- If the product of a variable and `f` is a form, then `f` is a form. -/
theorem mem_pol_of_X_mul {n : ℕ} {f : MvPolynomial σ K} {x : σ} (h : X x * f ∈ Pol σ K (n + 1)) :
    f ∈ Pol σ K n := by
  by_cases h0 : f = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨a, ha⟩ := exists_mem_pol_of_dvd h (mul_ne_zero (X_ne_zero x) h0) (dvd_mul_left f _)
  have h1 := mul_mem_pol (isHomogeneous_X K x) ha
  have := IsHomogeneous.inj_right h h1 (mul_ne_zero (X_ne_zero x) h0)
  obtain rfl : a = n := by omega
  exact ha

section Three

/-- The point `(1, 0, 0)`. -/
def e₀ : Fin 3 → K := ![1, 0, 0]

/-- The value of a form at `(1, 0, 0)` is the coefficient of the power of the first variable. -/
theorem coeff_single_eq {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f ∈ Pol (Fin 3) K d) :
    f.coeff (Finsupp.single 0 d) = eval e₀ f := by
  have h : Pol (Fin 3) K d ≤ LinearMap.eqLocus (lcoeff K (Finsupp.single 0 d))
      (aeval (R := K) (e₀ (K := K))).toLinearMap := by
    rw [pol_eq_span, span_le]
    rintro _ ⟨⟨m, hm⟩, rfl⟩
    change (monomial m (1 : K)).coeff _ = aeval (R := K) e₀ (monomial m (1 : K))
    rw [aeval_monomial, coeff_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm
    by_cases h1 : m 1 = 0 ∧ m 2 = 0
    · have : m = Finsupp.single 0 d := by
        ext i
        fin_cases i <;> simp [h1.1, h1.2]; omega
      simp [this, e₀]
    · have : m ≠ Finsupp.single 0 d := by
        rintro rfl
        simp at h1
      rw [ite_eq_right this]
      rcases not_and_or.1 h1 with h | h <;> simp [e₀, h]
  exact h hf

/-- A polynomial in three variables as a polynomial in the first variable. -/
noncomputable abbrev toPoly : MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  finSuccEquiv K 2

theorem natDegree_toPoly_le {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f ∈ Pol (Fin 3) K d) :
    (toPoly f).natDegree ≤ d := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree f 0).trans (IsHomogeneous.totalDegree_le hf)

theorem toPoly_monic {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f ∈ Pol (Fin 3) K d)
    (h1 : eval e₀ f = 1) : (toPoly f).Monic ∧ (toPoly f).natDegree = d := by
  have h2 : (toPoly f).coeff d = 1 := by
    ext m
    rw [finSuccEquiv_coeff_coeff, coeff_one]
    split_ifs with h
    · rw [← h, ← h1, ← coeff_single_eq hf]
      congr 1
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · refine IsHomogeneous.coeff_eq_zero hf fun h3 => h ?_
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at h3
      ext i
      have h4 := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      simp only [Finsupp.cons_zero, Finsupp.cons_succ] at h3
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  have h3 := natDegree_toPoly_le hf
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one d h3 h2,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h3 (by rw [h2]; exact one_ne_zero)⟩

/-- A form that is monic of degree `s` in the first variable has degree `s`. -/
theorem mem_pol_natDegree {a : ℕ} {p : MvPolynomial (Fin 3) K} (hp : p ∈ Pol (Fin 3) K a)
    (h : (toPoly p).Monic) : p ∈ Pol (Fin 3) K (toPoly p).natDegree := by
  have h1 : (toPoly p).coeff (toPoly p).natDegree = 1 := h
  have h2 := congrArg (fun r : MvPolynomial (Fin 2) K => r.coeff 0) h1
  simp only [finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_one_zero] at h2
  have h3 : (Finsupp.cons (toPoly p).natDegree (0 : Fin 2 →₀ ℕ)).degree = a := by
    by_contra hne
    rw [IsHomogeneous.coeff_eq_zero hp hne] at h2
    exact zero_ne_one h2
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at h3
  simp only [Finsupp.cons_zero, Finsupp.cons_succ, Finsupp.coe_zero, Pi.zero_apply,
    Finset.sum_const_zero, add_zero] at h3
  rwa [h3]

end Three

end ZanelloLevelFirstHalf
