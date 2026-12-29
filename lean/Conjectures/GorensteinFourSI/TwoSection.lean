import Conjectures.GorensteinFourSI.Frame
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Two general linear sections

This module states the external theorem on two general linear sections of a Gorenstein algebra of
codimension at most four and transfers it to the generic coordinates.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply con_mem hilbertFunction ann dualForms
  mem_ann_dualForms pol_eq_span ann_isLevelAlgebra IsLevelAlgebra)

variable {K : Type*} [Field K]

/-- The linear form with the given coefficients. -/
noncomputable def linForm (c : Fin 4 → K) : MvPolynomial (Fin 4) K := ∑ k, c k • X k

theorem linForm_mem (c : Fin 4 → K) : linForm c ∈ Pol (Fin 4) K 1 :=
  sum_mem fun k _ => smul_mem _ _ (isHomogeneous_X K k)

/-- **The two-section theorem**, as a statement about the field `K`. For every standard graded
Artinian Gorenstein quotient of the polynomial ring in four variables, of socle degree `e`, and for
two general linear forms `L` and `M`, the quotient by `(L, M)` vanishes in all degrees above
`e / 2`. The coefficients of the general pair are those at which a certain nonzero polynomial does
not vanish. Linear relations are allowed, so this includes all smaller codimensions. -/
def TwoSection (K : Type*) [Field K] : Prop :=
  ∀ (I : Ideal (MvPolynomial (Fin 4) K)) (e : ℕ), IsGorenstein I e →
    ∃ Q : MvPolynomial (Fin 2 × Fin 4) K, Q ≠ 0 ∧ ∀ c : Fin 2 → Fin 4 → K,
      eval (fun p => c p.1 p.2) Q ≠ 0 → ∀ j, e / 2 < j →
        ∀ f ∈ homogeneousSubmodule (Fin 4) K j, f ∈ I ⊔ Ideal.span {linForm (c 0), linForm (c 1)}

section Dual

variable {F : Type*} [Field F] {σ : Type*} [Finite σ]

/-- A nonzero form defines a Gorenstein algebra. -/
theorem kerIdeal_isGorenstein {Φ : Fun σ F} {e : ℕ} (hΦ : Φ ∈ Form σ F e) (h0 : Φ ≠ 0) :
    IsGorenstein (kerIdeal Φ) e := by
  refine ⟨ann_isLevelAlgebra ((span_singleton_le_iff_mem _ _).2 hΦ) (by simpa using h0), ?_⟩
  rw [hilbertFunction_symm hΦ (Nat.add_zero e), ← finrank_map_flip]
  have h1 : (Pol σ F 0).map (con.flip Φ) = span F {Φ} := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
        totalDegree_eq_zero_iff_eq_C] at hg
      rw [LinearMap.flip_apply, hg, C_eq_smul_one, map_smul, LinearMap.smul_apply,
        ZanelloLevelInterval.con_one]
      exact smul_mem _ _ (mem_span_singleton_self Φ)
    · rw [span_singleton_le_iff_mem]
      exact ⟨1, isHomogeneous_one σ F, ZanelloLevelInterval.con_one Φ⟩
  rw [h1, finrank_span_singleton h0]

/-- Every Gorenstein ideal is defined by a form. -/
theorem IsGorenstein.exists_form {I : Ideal (MvPolynomial σ F)} {e : ℕ} (hI : IsGorenstein I e) :
    ∃ Φ ∈ Form σ F e, Φ ≠ 0 ∧ I = kerIdeal Φ := by
  classical
  have hs := hI.level.isSystem
  have h1 := hs.finrank_eq 0 e (zero_add e)
  rw [ZanelloLevelInterval.der_zero, hI.type_one] at h1
  obtain ⟨Φ, hΦ, h0⟩ := (Submodule.ne_bot_iff _).1 hs.ne_bot
  have hfin := ZanelloLevelInterval.finite_of_le_form hs.le_form
  have h3 : span F {Φ} = dualForms I e :=
    eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).2 hΦ)
      (by rw [h1, finrank_span_singleton h0])
  have hform := hs.le_form hΦ
  refine ⟨Φ, hform, h0, le_antisymm ?_ ?_⟩
  · intro g hg
    rw [mem_kerIdeal]
    exact fun u => (mem_dualAnnihilator _).1 hΦ.2 _ (I.mul_mem_right u hg)
  · intro g hg
    rw [← sum_homogeneousComponent g]
    refine sum_mem fun j _ => ?_
    have hj := homogeneousComponent_isHomogeneous j g
    rcases lt_or_ge e j with h | h
    · exact ZanelloLevelInterval.pol_le_of_level hI.level h _ hj
    · refine mem_ann_dualForms hI.level (e - j) j (Nat.add_sub_cancel' h) _ hj ?_
      rw [← h3]
      exact homogeneousComponent_mem_of_mem (kerIdeal_isHomogeneous hform) hg j

omit [Finite σ] in
theorem mem_kerIdeal_con {Φ : Fun σ F} {P f : MvPolynomial σ F} :
    f ∈ kerIdeal (con P Φ) ↔ P * f ∈ kerIdeal Φ := by
  simp only [mem_kerIdeal, con_apply, mul_assoc]

omit [Finite σ] in
/-- If the forms of the complementary degree lie in `kerIdeal Φ + (L, M)`, no form outside
`kerIdeal Φ` is killed by `L` and `M`. -/
theorem mem_of_two {Φ : Fun σ F} {e l j : ℕ} (hΦ : Φ ∈ Form σ F e) (h : l + j = e)
    {L M : MvPolynomial σ F} (hp : ∀ f ∈ Pol σ F j, f ∈ kerIdeal Φ ⊔ Ideal.span {L, M})
    {v : MvPolynomial σ F} (hv : v ∈ Pol σ F l) (hL : L * v ∈ kerIdeal Φ)
    (hM : M * v ∈ kerIdeal Φ) : v ∈ kerIdeal Φ := by
  refine mem_kerIdeal_of_pol hΦ h hv fun u hu => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hp u hu)
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hb
  have h1 := mem_kerIdeal.1 ha v
  have h2 := mem_kerIdeal.1 hL c
  have h3 := mem_kerIdeal.1 hM d
  rw [show v * (a + (c * L + d * M)) = a * v + (L * v * c + M * v * d) by ring, map_add, map_add,
    h1, h2, h3, add_zero, add_zero]

end Dual

section Transfer

/-- Polynomials with parameters in the generic coordinates. -/
noncomputable def theta (K : Type*) [Field K] : MvPolynomial (Fin 4) (Par K) →+* Sf K :=
  (psi K : MvPolynomial (Fin 4) (Fr K) →+* Sf K).comp (map (algebraMap (Par K) (Fr K)))

theorem theta_monomial (d : Fin 4 →₀ ℕ) (a : Par K) :
    theta K (monomial d a) = algebraMap (Par K) (Fr K) a • phi K (monomial d 1) := by
  change psi K (map _ _) = _ • psi K (map _ _)
  rw [map_monomial, map_monomial, map_one, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem theta_map (u : MvPolynomial (Fin 4) K) :
    theta K (map (algebraMap K (Par K)) u) = phi K u := by
  change psi K (map _ (map _ u)) = psi K (map _ u)
  rw [map_map, ← IsScalarTower.algebraMap_eq]

theorem theta_C_mul_X (a : Par K) (k : Fin 4) :
    theta K (C a * X k) = algebraMap (Par K) (Fr K) a • phi K (X k) := by
  rw [C_mul_X_eq_monomial, theta_monomial, X]

/-- **Specialization.** If all forms of degree `j` over the ground field lie in the sum of an ideal
and two linear forms whose coefficients are values of polynomials, the same holds for the generic
values. -/
theorem pol_le_of_specialization {I : Ideal (MvPolynomial (Fin 4) K)} {j : ℕ}
    (c : Fin 2 → Fin 4 → Par K) (p : Fin 4 × Fin 4 → K)
    (h : ∀ f ∈ Pol (Fin 4) K j, f ∈ I ⊔ Ideal.span {linForm fun k => eval p (c 0 k),
      linForm fun k => eval p (c 1 k)})
    {J : Ideal (Sf K)} (hJ : ∀ f ∈ J, ∀ i, homogeneousComponent i f ∈ J)
    (hI : ∀ f ∈ I, phi K f ∈ J)
    (hc : ∀ t, ∑ k, algebraMap (Par K) (Fr K) (c t k) • phi K (X k) ∈ J) :
    ∀ f ∈ Pol (Fin 4) (Fr K) j, f ∈ J := by
  classical
  have := ZanelloLevelFirstHalf.finite_exponents (σ := Fin 4) j
  have := Fintype.ofFinite {d : Fin 4 →₀ ℕ // d.degree = j}
  have h1 : ∀ d : {d : Fin 4 →₀ ℕ // d.degree = j}, ∃ i ∈ I, ∃ q₀ q₁ : MvPolynomial (Fin 4) K,
      monomial d.1 (1 : K) = i + (q₀ * linForm (fun k => eval p (c 0 k)) +
        q₁ * linForm (fun k => eval p (c 1 k))) := by
    intro d
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h _ (isHomogeneous_monomial 1 d.2))
    obtain ⟨q₀, q₁, rfl⟩ := Ideal.mem_span_pair.1 hb
    exact ⟨a, ha, q₀, q₁, hab.symm⟩
  choose i hi q₀ q₁ hq using h1
  let Y : Fin 2 → MvPolynomial (Fin 4) (Par K) := fun t => ∑ k, C (c t k) * X k
  let r : {d : Fin 4 →₀ ℕ // d.degree = j} → MvPolynomial (Fin 4) (Par K) := fun d =>
    map (algebraMap K (Par K)) (i d) + (map (algebraMap K (Par K)) (q₀ d) * Y 0 +
      map (algebraMap K (Par K)) (q₁ d) * Y 1)
  have hY : ∀ t, theta K (Y t) ∈ J := by
    intro t
    rw [map_sum]
    simp only [theta_C_mul_X]
    exact hc t
  have hr : ∀ d, theta K (r d) ∈ J := by
    intro d
    rw [map_add, map_add, map_mul, map_mul, theta_map]
    exact J.add_mem (hI _ (hi d)) (J.add_mem (J.mul_mem_left _ (hY 0)) (J.mul_mem_left _ (hY 1)))
  have hev : ∀ d, map (eval p) (r d) = monomial d.1 1 := by
    intro d
    have h2 : ∀ u : MvPolynomial (Fin 4) K, map (eval p) (map (algebraMap K (Par K)) u) = u := by
      intro u
      rw [map_map]
      have : (eval p).comp (algebraMap K (Par K)) = RingHom.id K := by
        ext a
        simp [algebraMap_eq]
      rw [this, MvPolynomial.map_id]
    have h3 : ∀ t, map (eval p) (Y t) = linForm fun k => eval p (c t k) := by
      intro t
      rw [map_sum, linForm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_C, map_X, smul_eq_C_mul]
    rw [map_add, map_add, map_mul, map_mul, h2, h2, h2, h3, h3]
    exact (hq d).symm
  let B : Matrix {d : Fin 4 →₀ ℕ // d.degree = j} {d : Fin 4 →₀ ℕ // d.degree = j} (Par K) :=
    fun d d' => (r d).coeff d'.1
  have hB : B.map (eval p) = 1 := by
    ext d d'
    have h4 := congrArg (fun f : MvPolynomial (Fin 4) K => f.coeff d'.1) (hev d)
    simp only [coeff_map, coeff_monomial] at h4
    rw [Matrix.map_apply, h4, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  have hdet : B.det ≠ 0 := by
    intro h0
    have h5 := congrArg Matrix.det hB
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, Matrix.det_one] at h5
    exact zero_ne_one h5
  let B' := B.map (algebraMap (Par K) (Fr K))
  have hB' : IsUnit B'.det := by
    change IsUnit (B.map _).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hdet
  have hcomp : ∀ d, homogeneousComponent j (theta K (r d)) =
      ∑ d', B' d d' • phi K (monomial d'.1 1) := by
    intro d
    conv_lhs => rw [(r d).as_sum, map_sum, map_sum]
    have h6 : ∀ x ∈ (r d).support, homogeneousComponent j (theta K (monomial x ((r d).coeff x))) =
        if x.degree = j then algebraMap (Par K) (Fr K) ((r d).coeff x) • phi K (monomial x 1)
          else 0 := by
      intro x _
      rw [theta_monomial, map_smul, homogeneousComponent_of_mem
        (phi_mem_pol (isHomogeneous_monomial (1 : K) (rfl : x.degree = x.degree)))]
      simp only [eq_comm (a := j)]
      split_ifs with h7
      · rfl
      · rw [smul_zero]
    rw [Finset.sum_congr rfl h6, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij_ne_zero (fun d' _ _ => d'.1) (fun d' _ h7 => ?_)
      (fun a _ _ b _ _ hab => Subtype.ext hab) (fun x hx _ => ?_) fun d' _ _ => rfl
    · refine Finset.mem_filter.2 ⟨mem_support_iff.2 fun h8 => h7 ?_, d'.2⟩
      change algebraMap (Par K) (Fr K) ((r d).coeff d'.1) • _ = _
      rw [h8, map_zero, zero_smul]
    · exact ⟨⟨x, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, by assumption, rfl⟩
  have hmon : ∀ d : {d : Fin 4 →₀ ℕ // d.degree = j}, phi K (monomial d.1 1) ∈ J := by
    intro d
    have h7 : phi K (monomial d.1 1) =
        ∑ d', B'⁻¹ d d' • homogeneousComponent j (theta K (r d')) := by
      simp only [hcomp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hB',
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    rw [h7]
    exact (J.restrictScalars (Fr K)).sum_mem fun d' _ => smul_mem _ _ (hJ _ (hr d') j)
  intro f hf
  rw [pol_eq_span_phi] at hf
  refine (span_le (p := J.restrictScalars (Fr K))).2 ?_ hf
  rintro _ ⟨u, hu, rfl⟩
  rw [SetLike.mem_coe, pol_eq_span] at hu
  refine span_induction (p := fun u _ => phi K u ∈ J.restrictScalars (Fr K)) ?_
    (by rw [map_zero]; exact zero_mem _) (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun a u _ hu => ?_) hu
  · rintro _ ⟨d, rfl⟩
    exact hmon d
  · rw [smul_eq_C_mul, map_mul]
    exact J.mul_mem_left _ hu

end Transfer

section Generic

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The multiple of `X a` by the determinant is a combination of the images of the variables. -/
theorem sum_adjugate (a : Fin 4) :
    ∑ k, algebraMap (Par K) (Fr K) ((Matrix.mvPolynomialX (Fin 4) (Fin 4) K).adjugate a k) •
      phi K (X k) = (gmat K).det • X a := by
  have h1 : ∀ k, algebraMap (Par K) (Fr K)
      ((Matrix.mvPolynomialX (Fin 4) (Fin 4) K).adjugate a k) = (gmat K).adjugate a k := by
    intro k
    rw [gmat, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  simp only [h1, phi_X, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem pair_component_mem {Φ : Fun (Fin 4) K} {e : ℕ} (hΦ : Φ ∈ Form (Fin 4) K e) {Y Z : Sf K}
    (hY : Y ∈ Pol (Fin 4) (Fr K) 1) (hZ : Z ∈ Pol (Fin 4) (Fr K) 1) :
    ∀ f ∈ gen Φ ⊔ Ideal.span {Y, Z}, ∀ i, homogeneousComponent i f ∈ gen Φ ⊔ Ideal.span {Y, Z} := by
  have h1 : (gen Φ ⊔ Ideal.span {Y, Z}).IsHomogeneous (homogeneousSubmodule (Fin 4) (Fr K)) := by
    refine (kerIdeal_isHomogeneous (lift_mem hΦ)).sup (Ideal.homogeneous_span _ _ ?_)
    rintro f (rfl | rfl)
    · exact ⟨1, hY⟩
    · exact ⟨1, hZ⟩
  exact fun f hf i => homogeneousComponent_mem_of_mem h1 hf i

/-- Two rows of an invertible matrix over the ground field form a general pair. -/
theorem exists_good_matrix [Infinite K] (hK : TwoSection K) {Φ : Fun (Fin 4) K} {e : ℕ}
    (hΦ : Φ ∈ Form (Fin 4) K e) (h0 : Φ ≠ 0) {a b : Fin 4} (hab : a ≠ b) :
    ∃ R : Matrix (Fin 4) (Fin 4) K, R.det ≠ 0 ∧ ∀ j, e < 2 * j → ∀ f ∈ Pol (Fin 4) K j,
      f ∈ kerIdeal Φ ⊔ Ideal.span {linForm (R a), linForm (R b)} := by
  obtain ⟨Q, hQ, h⟩ := hK _ _ (kerIdeal_isGorenstein hΦ h0)
  let ρ : Fin 2 × Fin 4 → Fin 4 × Fin 4 := fun p => (if p.1 = 0 then a else b, p.2)
  have hρ : Function.Injective ρ := by
    rintro ⟨s, k⟩ ⟨t, l⟩ h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    refine Prod.ext ?_ h3
    change (if s = 0 then a else b) = if t = 0 then a else b at h2
    split_ifs at h2 with h4 h5 h5
    · exact h4.trans h5.symm
    · exact absurd h2 hab
    · exact absurd h2.symm hab
    · change s = t
      omega
  have h1 : rename ρ Q * (Matrix.mvPolynomialX (Fin 4) (Fin 4) K).det ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (rename_injective ρ hρ)).2 hQ)
      (Matrix.det_mvPolynomialX_ne_zero _ _)
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 × Fin 4 → K,
      eval p (rename ρ Q * (Matrix.mvPolynomialX (Fin 4) (Fin 4) K).det) ≠ 0 := by
    by_contra! h2
    exact h1 (MvPolynomial.funext fun x => by rw [h2, map_zero])
  rw [map_mul, eval_rename] at hp
  refine ⟨fun i k => p (i, k), ?_, fun j hj f hf => ?_⟩
  · have := right_ne_zero_of_mul hp
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at this
    have h2 : (Matrix.mvPolynomialX (Fin 4) (Fin 4) K).map (eval p) = fun i k => p (i, k) := by
      ext i k
      simp [Matrix.mvPolynomialX]
    rwa [h2] at this
  · have h3 := h (fun t k => p (if t = 0 then a else b, k)) (left_ne_zero_of_mul hp) j (by omega)
      f hf
    simpa using h3

theorem linForm_smul (s : K) (c : Fin 4 → K) : linForm (s • c) = s • linForm c := by
  simp [linForm, Finset.smul_sum, smul_smul]

theorem mem_span_scale {I : Ideal (MvPolynomial (Fin 4) K)} {s t : K} (hs : s ≠ 0) (ht : t ≠ 0)
    {c d : Fin 4 → K} {f : MvPolynomial (Fin 4) K}
    (hf : f ∈ I ⊔ Ideal.span {linForm c, linForm d}) :
    f ∈ I ⊔ Ideal.span {linForm fun k => s * c k, linForm fun k => t * d k} := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.1 hb
  refine add_mem (Ideal.mem_sup_left ha) (Ideal.mem_sup_right (Ideal.mem_span_pair.2
    ⟨s⁻¹ • p, t⁻¹ • q, ?_⟩))
  change _ * linForm (s • c) + _ * linForm (t • d) = _
  rw [linForm_smul, linForm_smul, smul_mul_smul_comm, smul_mul_smul_comm, inv_mul_cancel₀ hs,
    inv_mul_cancel₀ ht, one_smul, one_smul]

theorem eval_adjugate (R : Matrix (Fin 4) (Fin 4) K) (a k : Fin 4) :
    eval (fun p : Fin 4 × Fin 4 => R.adjugate p.1 p.2)
      ((Matrix.mvPolynomialX (Fin 4) (Fin 4) K).adjugate a k) = R.det ^ 2 * R a k := by
  have h1 : (eval fun p : Fin 4 × Fin 4 => R.adjugate p.1 p.2).mapMatrix
      (Matrix.mvPolynomialX (Fin 4) (Fin 4) K) = R.adjugate := by
    ext i k
    simp [Matrix.mvPolynomialX]
  have h2 := RingHom.map_adjugate (eval fun p : Fin 4 × Fin 4 => R.adjugate p.1 p.2)
    (Matrix.mvPolynomialX (Fin 4) (Fin 4) K)
  rw [h1, Matrix.adjugate_adjugate _ (by simp)] at h2
  have h3 := congrFun (congrFun h2 a) k
  simpa using h3

/-- The two-section theorem for two of the generic coordinates. -/
theorem pol_le_two [Infinite K] (hK : TwoSection K) {Φ : Fun (Fin 4) K} {e : ℕ}
    (hΦ : Φ ∈ Form (Fin 4) K e) (h0 : Φ ≠ 0) {a b : Fin 4} (hab : a ≠ b) {j : ℕ} (hj : e < 2 * j) :
    ∀ f ∈ Pol (Fin 4) (Fr K) j, f ∈ gen Φ ⊔ Ideal.span {X a, X b} := by
  obtain ⟨R, hR, h⟩ := exists_good_matrix hK hΦ h0 hab
  refine pol_le_of_specialization (I := kerIdeal Φ)
    (fun t k => (Matrix.mvPolynomialX (Fin 4) (Fin 4) K).adjugate (if t = 0 then a else b) k)
    (fun p => R.adjugate p.1 p.2) (fun f hf => ?_)
    (pair_component_mem hΦ (isHomogeneous_X _ a) (isHomogeneous_X _ b))
    (fun f hf => Ideal.mem_sup_left (phi_mem_gen.2 hf)) fun t => ?_
  · have h1 := h j hj f hf
    simp only [eval_adjugate, ite_true, one_ne_zero, ite_false]
    exact mem_span_scale (pow_ne_zero 2 hR) (pow_ne_zero 2 hR) h1
  · rw [sum_adjugate, smul_eq_C_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span ?_))
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl

theorem phi_C (c : K) : phi K (C c) = C (algebraMap K (Fr K) c) := by
  rw [phi_apply, map_C]
  exact (psi K).commutes _

/-- The two-section theorem for `X 3` and a suitable linear form over the ground field. -/
theorem exists_pol_le_const [Infinite K] (hK : TwoSection K) {Φ : Fun (Fin 4) K} {e : ℕ}
    (hΦ : Φ ∈ Form (Fin 4) K e) (h0 : Φ ≠ 0) : ∃ M ∈ Pol (Fin 4) K 1, ∀ j, e < 2 * j →
      ∀ f ∈ Pol (Fin 4) (Fr K) j, f ∈ gen Φ ⊔ Ideal.span {X 3, phi K M} := by
  obtain ⟨R, hR, h⟩ := exists_good_matrix hK hΦ h0 (show (3 : Fin 4) ≠ 0 by decide)
  refine ⟨linForm (R 0), linForm_mem _, fun j hj => ?_⟩
  refine pol_le_of_specialization (I := kerIdeal Φ)
    (fun t k => if t = 0 then (Matrix.mvPolynomialX (Fin 4) (Fin 4) K).adjugate 3 k else C (R 0 k))
    (fun p => R.adjugate p.1 p.2) (fun f hf => ?_)
    (pair_component_mem hΦ (isHomogeneous_X _ 3) (phi_mem_pol (linForm_mem _)))
    (fun f hf => Ideal.mem_sup_left (phi_mem_gen.2 hf)) fun t => ?_
  · have h1 := h j hj f hf
    simp only [eval_adjugate, ite_true, one_ne_zero, ite_false, eval_C]
    have h2 := mem_span_scale (pow_ne_zero 2 hR) one_ne_zero h1
    simpa only [one_mul] using h2
  · split_ifs
    · rw [sum_adjugate, smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))
    · refine Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ?_))
      rw [Set.mem_singleton_iff, linForm, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_C_mul (X k), map_mul, smul_eq_C_mul, phi_C, IsScalarTower.algebraMap_apply K (Par K)]
      rfl

theorem mem_gen_zero (f : Sf K) : f ∈ gen (0 : Fun (Fin 4) K) := by
  have h1 : lift (0 : Fun (Fin 4) K) = 0 := by
    refine LinearMap.ext fun g => ?_
    have hg : g ∈ span (Fr K) (Set.range (phi K)) := by rw [span_phi]; exact mem_top
    refine (span_le (p := LinearMap.ker (lift (0 : Fun (Fin 4) K)))).2 ?_ hg
    rintro _ ⟨u, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, lift_phi, LinearMap.zero_apply, map_zero]
  rw [gen, h1, mem_kerIdeal]
  exact fun u => rfl

theorem mem_gen_con {Φ : Fun (Fin 4) K} {P : MvPolynomial (Fin 4) K} {f : Sf K} :
    f ∈ gen (con P Φ) ↔ phi K P * f ∈ gen Φ := by
  have h1 : lift (con P Φ) = con (phi K P) (lift Φ) := by
    refine LinearMap.ext fun g => ?_
    have hg : g ∈ span (Fr K) (Set.range (phi K)) := by rw [span_phi]; exact mem_top
    refine span_induction (p := fun g _ => lift (con P Φ) g = con (phi K P) (lift Φ) g) ?_
      (by simp) (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun c a _ ha => by rw [map_smul, map_smul, ha]) hg
    rintro _ ⟨u, rfl⟩
    rw [lift_phi, con_apply, con_apply, ← map_mul, lift_phi]
  rw [gen, h1, mem_kerIdeal_con]

/-- A product of `t` suitable linear forms over the ground field is injective on the elements of
degree `l` killed by `X 3`, when `2 l + t` is at most the socle degree. -/
theorem exists_injective_product [Infinite K] (hK : TwoSection K) {Φ : Fun (Fin 4) K} {e l : ℕ}
    (hΦ : Φ ∈ Form (Fin 4) K e) (t : ℕ) (ht : 2 * l + t ≤ e) :
    ∃ P ∈ Pol (Fin 4) K t, ∀ v ∈ Pol (Fin 4) (Fr K) l, X 3 * v ∈ gen Φ → phi K P * v ∈ gen Φ →
      v ∈ gen Φ := by
  induction t with
  | zero => exact ⟨1, isHomogeneous_one _ K, fun v _ _ h => by rwa [map_one, one_mul] at h⟩
  | succ t ih =>
    obtain ⟨P, hP, h⟩ := ih (by omega)
    rcases eq_or_ne (con P Φ) 0 with h0 | h0
    · refine ⟨P * X 0, ZanelloLevelFirstHalf.mul_mem_pol hP (isHomogeneous_X K 0),
        fun v hv h3 _ => h v hv h3 ?_⟩
      rw [← mem_gen_con, h0]
      exact mem_gen_zero v
    · obtain ⟨M, hM, h1⟩ := exists_pol_le_const hK
        (con_mem hΦ hP (Nat.add_sub_cancel' (by omega : t ≤ e))) h0
      refine ⟨P * M, ZanelloLevelFirstHalf.mul_mem_pol hP hM, fun v hv h3 h4 => h v hv h3 ?_⟩
      rw [← mem_gen_con]
      refine mem_of_two (lift_mem (con_mem hΦ hP (Nat.add_sub_cancel' (by omega : t ≤ e))))
        (Nat.add_sub_cancel' (by omega : l ≤ e - t)) (h1 _ (by omega)) hv ?_ ?_
      · exact mem_gen_con.2 (Ideal.mul_mem_left _ _ h3)
      · rw [map_mul] at h4
        rw [mem_gen_con, ← mul_assoc]
        exact h4

end Generic

end GorensteinFourSI
