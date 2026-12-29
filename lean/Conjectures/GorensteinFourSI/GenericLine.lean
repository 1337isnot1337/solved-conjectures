import Conjectures.GorensteinFourSI.Line
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Restriction to the generic line

An irreducible polynomial over the ground field restricts to an irreducible polynomial on the
generic line, or to a constant. Hence every factor of the restriction of a form over the ground
field is, up to a scalar, the restriction of a form over the ground field.
-/

namespace GorensteinFourSI

open MvPolynomial
open ZanelloLevelInterval (Pol)

section Homogeneous

variable {F : Type*} [Field F] {σ : Type*}

/-- The substitution `X i ↦ X i * s` with a new variable `s`. -/
noncomputable def scaleHom (F σ : Type*) [Field F] :
    MvPolynomial σ F →ₐ[F] Polynomial (MvPolynomial σ F) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

theorem scaleHom_of_mem {n : ℕ} {f : MvPolynomial σ F} (hf : f ∈ Pol σ F n) :
    scaleHom F σ f = Polynomial.C f * Polynomial.X ^ n := by
  rw [ZanelloLevelInterval.pol_eq_span] at hf
  refine Submodule.span_induction (p := fun f _ => scaleHom F σ f =
    Polynomial.C f * Polynomial.X ^ n) ?_ (by simp) (fun a b _ _ ha hb => ?_)
    (fun c a _ ha => ?_) hf
  · rintro _ ⟨⟨d, hdn⟩, rfl⟩
    have hd : n = ∑ i ∈ d.support, d i := by rw [← hdn, Finsupp.degree_apply]
    change scaleHom F σ (monomial d 1) = Polynomial.C (monomial d 1) * _
    rw [scaleHom, aeval_monomial, map_one, one_mul, hd, monomial_eq, map_one, one_mul]
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod,
      map_pow]
  · rw [map_add, map_add, ha, hb, add_mul]
  · rw [map_smul, ha, smul_eq_C_mul, Algebra.smul_def, map_mul, mul_assoc]
    rfl

theorem scaleHom_coeff (f : MvPolynomial σ F) (j : ℕ) :
    (scaleHom F σ f).coeff j = homogeneousComponent j f := by
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
  have h : ∀ m, scaleHom F σ (homogeneousComponent m f) =
      Polynomial.C (homogeneousComponent m f) * Polynomial.X ^ m := fun m =>
    scaleHom_of_mem (homogeneousComponent_isHomogeneous m f)
  simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h1
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]

/-- The factors of a nonzero form are forms. -/
theorem homogeneous_of_mul {n : ℕ} {P Q : MvPolynomial σ F} (h : P * Q ∈ Pol σ F n)
    (h0 : P * Q ≠ 0) : ∃ m ≤ n, P ∈ Pol σ F m ∧ Q ∈ Pol σ F (n - m) := by
  have hP : P ≠ 0 := left_ne_zero_of_mul h0
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h0
  have hne : ∀ f : MvPolynomial σ F, f ≠ 0 → scaleHom F σ f ≠ 0 := by
    intro f hf h1
    refine hf ?_
    rw [← sum_homogeneousComponent f]
    exact Finset.sum_eq_zero fun j _ => by rw [← scaleHom_coeff, h1, Polynomial.coeff_zero]
  have h1 := scaleHom_of_mem h
  rw [map_mul] at h1
  have h2 := Polynomial.natDegree_mul (hne P hP) (hne Q hQ)
  have h3 := Polynomial.natTrailingDegree_mul (hne P hP) (hne Q hQ)
  rw [h1, Polynomial.natDegree_C_mul_X_pow _ _ h0] at h2
  rw [h1, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.natTrailingDegree_monomial h0] at h3
  have h4 := Polynomial.natTrailingDegree_le_natDegree (scaleHom F σ P)
  have h5 := Polynomial.natTrailingDegree_le_natDegree (scaleHom F σ Q)
  have key : ∀ f : MvPolynomial σ F,
      (scaleHom F σ f).natTrailingDegree = (scaleHom F σ f).natDegree →
        f ∈ Pol σ F (scaleHom F σ f).natDegree := by
    intro f hf
    have h6 : ∀ j, j ≠ (scaleHom F σ f).natDegree → homogeneousComponent j f = 0 := by
      intro j hj
      rw [← scaleHom_coeff]
      rcases Nat.lt_or_gt_of_ne hj with h7 | h7
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt h7
    conv_rhs => rw [← sum_homogeneousComponent f]
    refine sum_mem fun j _ => ?_
    by_cases hj : j = (scaleHom F σ f).natDegree
    · rw [← hj]
      exact homogeneousComponent_isHomogeneous j f
    · rw [h6 j hj]
      exact zero_mem _
  refine ⟨(scaleHom F σ P).natDegree, by omega, key P (by omega), ?_⟩
  have h6 := key Q (by omega)
  rwa [show (scaleHom F σ Q).natDegree = n - (scaleHom F σ P).natDegree by omega] at h6

end Homogeneous

section Shear

variable (K : Type*) [Field K]

/-- The restriction to the generic line, in an affine coordinate, with polynomial coefficients. -/
noncomputable def lineA : MvPolynomial (Fin 4) K →+* Polynomial (Par K) :=
  eval₂Hom (Polynomial.C.comp C) fun k =>
    Polynomial.C (X (k, 0)) + Polynomial.X * Polynomial.C (X (k, 1))

/-- The inclusion by the first column of the generic matrix. -/
noncomputable def colA : MvPolynomial (Fin 4) K →+* Polynomial (Par K) :=
  Polynomial.C.comp (rename fun k => (k, 0)).toRingHom

/-- The substitution that adds a multiple of the second column to the first one. -/
noncomputable def shear (s : Par K) : Polynomial (Par K) →+* Polynomial (Par K) :=
  Polynomial.eval₂RingHom (eval₂Hom (Polynomial.C.comp C) fun p =>
    if p.2 = 0 then Polynomial.C (X p) + Polynomial.X * Polynomial.C (s * X (p.1, 1))
      else Polynomial.C (X p)) Polynomial.X

variable {K}

theorem shear_C (s : Par K) (a : Par K) : shear K s (Polynomial.C a) =
    eval₂ (Polynomial.C.comp C) (fun p : Fin 4 × Fin 4 =>
      if p.2 = 0 then Polynomial.C (X p) + Polynomial.X * Polynomial.C (s * X (p.1, 1))
        else Polynomial.C (X p)) a := by
  rw [shear, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

theorem shear_X (s : Par K) : shear K s Polynomial.X = Polynomial.X := by
  rw [shear, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem shear_comp (c : K) : (shear K (C c)).comp (shear K (C (-c))) = RingHom.id _ := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, shear_C, RingHom.id_apply]
    have h : ((shear K (C c)).comp (eval₂Hom (Polynomial.C.comp C) fun p : Fin 4 × Fin 4 =>
        if p.2 = 0 then Polynomial.C (X p) + Polynomial.X * Polynomial.C (C (-c) * X (p.1, 1))
          else Polynomial.C (X p))) = (Polynomial.C : Par K →+* _) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun p => ?_
      · rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_C, RingHom.comp_apply, shear_C, eval₂_C]
        rfl
      · rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_X]
        split_ifs with hp
        · rw [map_add, map_mul, shear_X, shear_C, shear_C, eval₂_X, ite_eq_left hp, eval₂_mul,
            eval₂_C, eval₂_X, ite_eq_right (by simp)]
          simp only [map_mul, map_neg, RingHom.comp_apply]
          ring
        · rw [shear_C, eval₂_X, ite_eq_right hp]
    exact RingHom.congr_fun h a
  · rw [RingHom.comp_apply, shear_X, shear_X]
    rfl

theorem shear_colA (f : MvPolynomial (Fin 4) K) : shear K (C 1) (colA K f) = lineA K f := by
  have h : (shear K (C 1)).comp (colA K) = lineA K := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
    · rw [RingHom.comp_apply, colA, RingHom.comp_apply]
      change shear K (C 1) (Polynomial.C (rename _ (C r))) = _
      rw [rename_C, shear_C, eval₂_C, lineA, coe_eval₂Hom, eval₂_C]
    · rw [RingHom.comp_apply, colA, RingHom.comp_apply]
      change shear K (C 1) (Polynomial.C (rename _ (X k))) = _
      rw [rename_X, shear_C, eval₂_X, ite_eq_left rfl, lineA, coe_eval₂Hom, eval₂_X, map_one,
        one_mul]
  exact RingHom.congr_fun h f

/-- The substitution as an automorphism. -/
noncomputable def shearEquiv : Polynomial (Par K) ≃+* Polynomial (Par K) :=
  RingEquiv.ofRingHom (shear K (C 1)) (shear K (C (-1))) (shear_comp 1)
    (by simpa using shear_comp (K := K) (-1))

theorem prime_colA {f : MvPolynomial (Fin 4) K} (hf : Prime f) : Prime (colA K f) := by
  change Prime (Polynomial.C (rename (fun k : Fin 4 => (k, (0 : Fin 4))) f))
  rw [Polynomial.prime_C_iff]
  let j : Fin 4 ≃ Set.range fun k : Fin 4 => (k, (0 : Fin 4)) :=
    Equiv.ofInjective _ fun a b h => congrArg Prod.fst h
  have h1 : rename (fun k : Fin 4 => (k, (0 : Fin 4))) f =
      rename ((↑) : (Set.range fun k : Fin 4 => (k, (0 : Fin 4))) → Fin 4 × Fin 4)
        (renameEquiv K j f) := by
    rw [renameEquiv_apply, rename_rename]
    rfl
  rw [h1, prime_rename_iff]
  exact (MulEquiv.prime_iff (renameEquiv K j)).2 hf

theorem prime_lineA {f : MvPolynomial (Fin 4) K} (hf : Prime f) : Prime (lineA K f) := by
  rw [← shear_colA]
  exact (MulEquiv.prime_iff (shearEquiv (K := K))).2 (prime_colA hf)

/-- Divisibility on the generic line, over the polynomials, descends to the ground field. -/
theorem dvd_of_lineA_dvd {P f : MvPolynomial (Fin 4) K} (h : lineA K P ∣ lineA K f) : P ∣ f := by
  rw [← shear_colA, ← shear_colA] at h
  have h1 : colA K P ∣ colA K f := by
    have h2 := map_dvd (shearEquiv (K := K)).symm h
    change (shearEquiv (K := K)).symm (shearEquiv (colA K P)) ∣
      (shearEquiv (K := K)).symm (shearEquiv (colA K f)) at h2
    rwa [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h2
  -- a retraction of the first column
  let r : Polynomial (Par K) →+* MvPolynomial (Fin 4) K :=
    (aeval fun p : Fin 4 × Fin 4 => (X p.1 : MvPolynomial (Fin 4) K)).toRingHom.comp
      (Polynomial.evalRingHom 0)
  have h3 : ∀ u, r (colA K u) = u := by
    intro u
    change aeval _ (Polynomial.eval 0 (Polynomial.C (rename _ u))) = u
    rw [Polynomial.eval_C, aeval_rename]
    exact aeval_X_left_apply u
  have h4 := map_dvd r h1
  rwa [h3, h3] at h4

end Shear

section Affine

variable {F : Type*} [Field F]

/-- The affine coordinate on the line. -/
noncomputable def deh : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F := aeval ![1, Polynomial.X]

theorem deh_monomial (d : Fin 2 →₀ ℕ) : deh (monomial d (1 : F)) = Polynomial.X ^ d 1 := by
  rw [deh, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp

theorem natDegree_deh_le {n : ℕ} {g : MvPolynomial (Fin 2) F} (hg : g ∈ Pol (Fin 2) F n) :
    (deh g).natDegree ≤ n := by
  rw [ZanelloLevelInterval.pol_eq_span] at hg
  refine Submodule.span_induction (p := fun g _ => (deh g).natDegree ≤ n) ?_ (by simp)
    (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hg
  · rintro _ ⟨d, rfl⟩
    have hd := d.2
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    rw [deh_monomial, Polynomial.natDegree_X_pow]
    omega
  · rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ha hb)
  · rw [map_smul]
    exact (Polynomial.natDegree_smul_le _ _).trans ha

/-- The coefficients of the affine polynomial are the coefficients of the form. -/
theorem coeff_deh {n j : ℕ} (hj : j ≤ n) {g : MvPolynomial (Fin 2) F} (hg : g ∈ Pol (Fin 2) F n) :
    (deh g).coeff j = g.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
  classical
  rw [ZanelloLevelInterval.pol_eq_span] at hg
  refine Submodule.span_induction (p := fun g _ => (deh g).coeff j =
    g.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j)) ?_ (by simp)
    (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hg
  · rintro _ ⟨d, rfl⟩
    have hd := d.2
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    rw [deh_monomial, Polynomial.coeff_X_pow, coeff_monomial]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · ext i
      fin_cases i
      · simp
        omega
      · simp [h]
    · rw [h]
      simp
  · rw [map_add, Polynomial.coeff_add, ha, hb]
    rfl
  · rw [map_smul, Polynomial.coeff_smul, ha]
    rfl

theorem deh_injOn {n : ℕ} {g : MvPolynomial (Fin 2) F} (hg : g ∈ Pol (Fin 2) F n)
    (h : deh g = 0) : g = 0 := by
  ext d
  change g.coeff d = 0
  by_cases hd : d.degree = n
  · have hd' := hd
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd'
    have h1 := coeff_deh (j := d 1) (by omega) hg
    rw [h, Polynomial.coeff_zero] at h1
    rw [h1]
    congr 1
    ext i
    fin_cases i
    · simp
      omega
    · simp
  · exact IsHomogeneous.coeff_eq_zero hg hd

end Affine

section Line

variable {K : Type*} [Field K]

/-- The restriction of a polynomial over the ground field to the generic line. -/
noncomputable def lineMap (K : Type*) [Field K] :
    MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 2) (Fr K) :=
  (lineRestr K : Sf K →+* MvPolynomial (Fin 2) (Fr K)).comp (phi K)

theorem lineMap_apply (f : MvPolynomial (Fin 4) K) : lineMap K f = lineRestr K (phi K f) := rfl

theorem lineMap_mem {f : MvPolynomial (Fin 4) K} {n : ℕ} (hf : f ∈ Pol (Fin 4) K n) :
    lineMap K f ∈ Pol (Fin 2) (Fr K) n := restr_mem (phi_mem_pol hf)

theorem lineMap_X (k : Fin 4) : lineMap K (X k) = gmat K k 0 • X 0 + gmat K k 1 • X 1 := by
  rw [lineMap_apply, phi_X, map_sum, Fin.sum_univ_four]
  simp only [map_smul]
  simp [restr]

theorem deh_lineMap (f : MvPolynomial (Fin 4) K) :
    deh (lineMap K f) = (lineA K f).map (algebraMap (Par K) (Fr K)) := by
  have h : ((deh : MvPolynomial (Fin 2) (Fr K) →ₐ[Fr K] _) : _ →+* Polynomial (Fr K)).comp
      (lineMap K) = (Polynomial.mapRingHom (algebraMap (Par K) (Fr K))).comp (lineA K) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, lineMap_apply, phi_C, lineA, coe_eval₂Hom,
        eval₂_C]
      change deh (lineRestr K (C _)) = Polynomial.map _ (Polynomial.C (C r))
      rw [Polynomial.map_C, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K (Par K) (Fr K)]
      rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, lineMap_X, lineA, coe_eval₂Hom, eval₂_X]
      change deh _ = Polynomial.map _ _
      rw [map_add, map_smul, map_smul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, Polynomial.map_X, gmat_apply, gmat_apply]
      rw [deh, aeval_X, aeval_X]
      change _ • (1 : Polynomial (Fr K)) + _ • Polynomial.X = _
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, mul_one, mul_comm Polynomial.X]
  exact RingHom.congr_fun h f

theorem lineA_injective : Function.Injective (lineA K) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have := dvd_of_lineA_dvd (P := 0) (f := f) (by rw [hf, map_zero])
  exact zero_dvd_iff.1 this

theorem map_injective' : Function.Injective
    (Polynomial.map (algebraMap (Par K) (Fr K)) : Polynomial (Par K) → _) :=
  Polynomial.map_injective _ (IsFractionRing.injective _ _)

theorem lineMap_injective : Function.Injective (lineMap K) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 := deh_lineMap f
  rw [hf, map_zero] at h1
  refine lineA_injective ((map_zero (lineA K)).symm ▸ map_injective' ?_)
  rw [← h1, Polynomial.map_zero]

theorem coeff_prod_sum {R ι : Type*} [CommRing R] (s : Finset ι) (p : ι → Polynomial R)
    (d : ι → ℕ) (h : ∀ k ∈ s, (p k).natDegree ≤ d k) :
    (∏ k ∈ s, p k).natDegree ≤ ∑ k ∈ s, d k ∧
      (∏ k ∈ s, p k).coeff (∑ k ∈ s, d k) = ∏ k ∈ s, (p k).coeff (d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have h3 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add h3 h1), by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h3 h1, h2]⟩

/-- The restriction of a nonzero form has the same degree in the affine coordinate. -/
theorem natDegree_lineA {n : ℕ} {f : MvPolynomial (Fin 4) K} (hf : f ∈ Pol (Fin 4) K n)
    (h0 : f ≠ 0) : (lineA K f).natDegree = n := by
  have h1 : (lineA K f).natDegree ≤ n := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Par K) (Fr K)),
      ← deh_lineMap]
    exact natDegree_deh_le (lineMap_mem hf)
  refine le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero ?_)
  have h2 : (lineA K f).coeff n = rename (fun k => (k, 1)) f := by
    rw [ZanelloLevelInterval.pol_eq_span] at hf
    refine Submodule.span_induction (p := fun f _ => (lineA K f).coeff n =
      rename (fun k => (k, 1)) f) ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hf
    · rintro _ ⟨⟨d, hdn⟩, rfl⟩
      change (lineA K (monomial d 1)).coeff n = rename _ (monomial d 1)
      rw [lineA, coe_eval₂Hom, eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
        monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
      have h3 : n = ∑ k, d k := by rw [← Finsupp.degree_eq_sum, hdn]
      rw [h3, (coeff_prod_sum Finset.univ _ d fun k _ => ?_).2]
      · refine Finset.prod_congr rfl fun k _ => ?_
        have h4 := Polynomial.coeff_pow_of_natDegree_le (p := Polynomial.C (X (k, 0) : Par K) +
          Polynomial.X * Polynomial.C (X (k, 1))) (n := 1) (m := d k) (by compute_degree)
        rw [mul_one] at h4
        rw [h4]
        simp
      · refine (Polynomial.natDegree_pow_le).trans ?_
        have h5 : (Polynomial.C (X (k, 0) : Par K) +
          Polynomial.X * Polynomial.C (X (k, 1))).natDegree ≤ 1 := by compute_degree
        exact (Nat.mul_le_mul_left _ h5).trans (Nat.mul_one _).le
    · rw [map_add, Polynomial.coeff_add, ha, hb, map_add]
    · rw [smul_eq_C_mul, map_mul, map_mul, ← ha, rename_C, lineA, coe_eval₂Hom, eval₂_C]
      change (Polynomial.C (C c) * _).coeff n = _
      rw [Polynomial.coeff_C_mul]
  rw [h2]
  exact (map_ne_zero_iff _ (rename_injective _ fun a b h => congrArg Prod.fst h)).2 h0

/-- The restriction of a nonzero form has no nonconstant factor that is constant on the line. -/
theorem isPrimitive_lineA (P : MvPolynomial (Fin 4) K) : ∀ n, P ∈ Pol (Fin 4) K n → P ≠ 0 →
    (lineA K P).IsPrimitive := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun _ _ h => absurd rfl h
  | h₂ u hu =>
    intro _ _ _
    exact Polynomial.isPrimitive_iff_isUnit_of_C_dvd.2 fun a ha =>
      Polynomial.isUnit_C.1 (isUnit_of_dvd_unit ha (hu.map (lineA K)))
  | h₃ a p ha hp ih =>
    intro n hn h0
    obtain ⟨m, hm, h1, h2⟩ := homogeneous_of_mul hn h0
    rw [map_mul]
    let _ : NormalizedGCDMonoid (Par K) := Classical.choice inferInstance
    refine Polynomial.IsPrimitive.mul ?_ (ih _ h2 ha)
    refine (prime_lineA hp).irreducible.isPrimitive ?_
    rw [natDegree_lineA h1 hp.ne_zero]
    rintro rfl
    rw [ZanelloLevelInterval.Pol, mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at h1
    refine hp.not_isUnit ?_
    rw [h1]
    refine (IsUnit.mk0 _ fun h3 => hp.ne_zero ?_).map C
    rw [h1, h3, map_zero]

/-- Divisibility on the generic line descends to the ground field. -/
theorem dvd_of_lineMap_dvd {n : ℕ} {P f : MvPolynomial (Fin 4) K} (hP : P ∈ Pol (Fin 4) K n)
    (h0 : P ≠ 0) (h : lineMap K P ∣ lineMap K f) : P ∣ f := by
  have h1 := map_dvd (deh : MvPolynomial (Fin 2) (Fr K) →ₐ[Fr K] _) h
  rw [deh_lineMap, deh_lineMap] at h1
  exact dvd_of_lineA_dvd
    ((isPrimitive_lineA P n hP h0).dvd_of_fraction_map_dvd_fraction_map (K := Fr K) h1)

/-- The factors on the generic line come from factors over the ground field. -/
theorem exists_factor_affine (f : MvPolynomial (Fin 4) K) (h0 : f ≠ 0) : ∀ p : Polynomial (Fr K),
    p ∣ (lineA K f).map (algebraMap (Par K) (Fr K)) →
      ∃ P, P ∣ f ∧ Associated p ((lineA K P).map (algebraMap (Par K) (Fr K))) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ u hu =>
    intro p hp
    refine ⟨1, one_dvd _, ?_⟩
    rw [map_one, Polynomial.map_one, associated_one_iff_isUnit]
    exact isUnit_of_dvd_unit hp ((hu.map (lineA K)).map
      (Polynomial.mapRingHom (algebraMap (Par K) (Fr K))))
  | h₃ a π ha hπ ih =>
    intro p hp
    rw [map_mul, Polynomial.map_mul] at hp
    obtain ⟨p₁, p₂, h1, h2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hp
    obtain ⟨P, hP, hP'⟩ := ih ha p₂ h2
    have h3 : IsUnit p₁ ∨ Associated p₁ ((lineA K π).map (algebraMap (Par K) (Fr K))) := by
      have hpr := prime_lineA hπ
      by_cases hd : (lineA K π).natDegree = 0
      · left
        refine isUnit_of_dvd_unit h1 ?_
        have h4 : ((lineA K π).map (algebraMap (Par K) (Fr K))).natDegree = 0 := by
          rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Par K) (Fr K)), hd]
        rw [Polynomial.eq_C_of_natDegree_eq_zero h4]
        refine Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun h5 => hpr.ne_zero (map_injective' ?_))
        rw [Polynomial.map_zero, Polynomial.eq_C_of_natDegree_eq_zero h4, h5, map_zero]
      · have h4 := (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := Fr K)
          (hpr.irreducible.isPrimitive hd)).1 hpr.irreducible
        exact (h4.dvd_iff.1 h1).imp id fun h => h.symm
    rcases h3 with h3 | h3
    · exact ⟨P, hP.mul_left π, (associated_isUnit_mul_left_iff h3).2 hP'⟩
    · refine ⟨π * P, mul_dvd_mul_left π hP, ?_⟩
      rw [map_mul, Polynomial.map_mul]
      exact h3.mul_mul hP'

/-- **Factors on the generic line.** A binary form that divides the restriction of a nonzero form
`f` over the ground field is a multiple of the restriction of a divisor of `f` over the ground
field. -/
theorem exists_factor {n d : ℕ} {f : MvPolynomial (Fin 4) K} (hf : f ∈ Pol (Fin 4) K n)
    (h0 : f ≠ 0) {g : MvPolynomial (Fin 2) (Fr K)} (hg : g ∈ Pol (Fin 2) (Fr K) d)
    (h : g ∣ lineMap K f) :
    ∃ P ∈ Pol (Fin 4) K d, P ∣ f ∧ ∃ c : Fr K, c ≠ 0 ∧ g = c • lineMap K P := by
  have hne : lineMap K f ≠ 0 := (map_ne_zero_iff _ lineMap_injective).2 h0
  obtain ⟨h', hh⟩ := h
  obtain ⟨d', hd', hg', hh'⟩ := homogeneous_of_mul (P := g) (Q := h') (hh ▸ lineMap_mem hf)
    (hh ▸ hne)
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hh ▸ hne)
  obtain rfl : d = d' := IsHomogeneous.inj_right hg hg' hg0
  have h1 : deh g * deh h' = (lineA K f).map (algebraMap (Par K) (Fr K)) := by
    rw [← map_mul, ← hh, deh_lineMap]
  have hinj := IsFractionRing.injective (Par K) (Fr K)
  have hm0 : (lineA K f).map (algebraMap (Par K) (Fr K)) ≠ 0 := by
    rw [← deh_lineMap]
    exact fun h2 => hne (deh_injOn (lineMap_mem hf) h2)
  have h2 : (deh g).natDegree = d := by
    have h3 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul (h1 ▸ hm0))
      (right_ne_zero_of_mul (h1 ▸ hm0)), Polynomial.natDegree_map_eq_of_injective hinj,
      natDegree_lineA hf h0] at h3
    have h4 := natDegree_deh_le hg
    have h5 := natDegree_deh_le hh'
    omega
  obtain ⟨P, ⟨Q, rfl⟩, hP⟩ := exists_factor_affine f h0 (deh g) ⟨_, h1.symm⟩
  obtain ⟨m, -, hPm, -⟩ := homogeneous_of_mul hf h0
  have hP0 : P ≠ 0 := left_ne_zero_of_mul h0
  have h3 : m = d := by
    rw [← h2, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hP),
      Polynomial.natDegree_map_eq_of_injective hinj, natDegree_lineA hPm hP0]
  subst h3
  refine ⟨P, hPm, dvd_mul_right P Q, ?_⟩
  obtain ⟨u, hu⟩ := hP.symm
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  refine ⟨c, hc.ne_zero, sub_eq_zero.1 (deh_injOn (sub_mem hg
    (Submodule.smul_mem _ _ (lineMap_mem hPm))) ?_)⟩
  rw [map_sub, map_smul, deh_lineMap, ← hu, ← hcu, Polynomial.smul_eq_C_mul, mul_comm, sub_self]

end Line

end GorensteinFourSI
