import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# Generic points of plane curves

Two facts about an irreducible polynomial in two variables are used throughout.
It stays irreducible over every extension of an algebraically closed field, and any two of its
generic points in algebraically closed fields are related by a field embedding.
-/

open Polynomial

namespace Erdos104UnitCircles

/-- A finitely generated domain over an algebraically closed field has a point at which a given
nonzero element does not vanish. -/
lemma exists_point {𝕜 A : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CommRing A] [IsDomain A] [Algebra 𝕜 A]
    [Algebra.FiniteType 𝕜 A] (c : A) (hc : c ≠ 0) : ∃ ψ : A →ₐ[𝕜] 𝕜, ψ c ≠ 0 := by
  let L := Localization.Away c
  have hn : Nontrivial L :=
    (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hc)).nontrivial
  have hft : Algebra.FiniteType 𝕜 L :=
    Algebra.FiniteType.trans (S := A) inferInstance
      (RingHom.finiteType_algebraMap.mp (RingHom.finiteType_holdsForLocalizationAway L c))
  obtain ⟨M, hM⟩ := Ideal.exists_maximal L
  let : Field (L ⧸ M) := Ideal.Quotient.field M
  have hft2 : Algebra.FiniteType 𝕜 (L ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ 𝕜 M) (Ideal.Quotient.mkₐ_surjective 𝕜 M)
  have hfin : Module.Finite 𝕜 (L ⧸ M) := finite_of_finite_type_of_isJacobsonRing 𝕜 (L ⧸ M)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := 𝕜) (K := L ⧸ M)
  let e : 𝕜 ≃ₐ[𝕜] (L ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId 𝕜 _) hbij
  refine ⟨(e.symm : (L ⧸ M) →ₐ[𝕜] 𝕜).comp
    ((Ideal.Quotient.mkₐ 𝕜 M).comp (IsScalarTower.toAlgHom 𝕜 A L)), ?_⟩
  have hu : IsUnit (algebraMap A L c) := IsLocalization.Away.algebraMap_isUnit c
  exact (((hu.map (Ideal.Quotient.mkₐ 𝕜 M)).map (e.symm : (L ⧸ M) →ₐ[𝕜] 𝕜))).ne_zero

section coeffs

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change of a polynomial in two variables. -/
noncomputable abbrev bmap (φ : R →+* S) (f : R[X][X]) : S[X][X] := f.map (mapRingHom φ)

lemma coeff_bmap (φ : R →+* S) (f : R[X][X]) (i j : ℕ) :
    ((bmap φ f).coeff i).coeff j = φ ((f.coeff i).coeff j) := by
  simp [bmap]

lemma bmap_mul (φ : R →+* S) (f g : R[X][X]) : bmap φ (f * g) = bmap φ f * bmap φ g :=
  Polynomial.map_mul _

lemma bmap_bmap {T : Type*} [CommRing T] (φ : R →+* S) (ψ : S →+* T) (f : R[X][X]) :
    bmap ψ (bmap φ f) = bmap (ψ.comp φ) f := by
  ext i j; simp only [coeff_bmap, RingHom.comp_apply]

lemma isUnit_iff_coeff [IsDomain R] (f : R[X][X]) (hf : f ≠ 0) (hR : ∀ r : R, r ≠ 0 → IsUnit r) :
    IsUnit f ↔ ∀ i j, (i, j) ≠ (0, 0) → (f.coeff i).coeff j = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := Polynomial.isUnit_iff.mp h
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hg
    intro i j hij
    rw [coeff_C]
    split_ifs with h1
    · rw [coeff_C, ite_eq_right]
      rintro rfl; exact hij (by rw [h1])
    · simp
  · intro h
    have h1 : f = C (C ((f.coeff 0).coeff 0)) := by
      ext i j
      rw [coeff_C]
      split_ifs with h1
      · rw [coeff_C]; split_ifs with h2
        · rw [h1, h2]
        · exact h i j (by simp [h2])
      · simpa using h i j (by simp [h1])
    rw [h1]
    refine (hR _ fun h0 => hf ?_).map (C.comp C)
    rw [h1, h0]; simp

end coeffs

/-- An irreducible polynomial in two variables over an algebraically closed field stays irreducible
after any field extension. -/
theorem irreducible_bmap {𝕜 K : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Field K] (φ : 𝕜 →+* K)
    {f : 𝕜[X][X]} (hf : Irreducible f) : Irreducible (bmap φ f) := by
  classical
  let := φ.toAlgebra
  have hinj : Function.Injective (bmap φ) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ φ.injective)
  have hf0 : bmap φ f ≠ 0 := fun h => hf.ne_zero (hinj (by simpa [bmap] using h))
  have uK : ∀ r : K, r ≠ 0 → IsUnit r := fun r hr => isUnit_iff_ne_zero.mpr hr
  have uk : ∀ r : 𝕜, r ≠ 0 → IsUnit r := fun r hr => isUnit_iff_ne_zero.mpr hr
  refine ⟨fun h => hf.not_isUnit ?_, fun g h hgh => ?_⟩
  · rw [isUnit_iff_coeff _ hf0 uK] at h
    rw [isUnit_iff_coeff _ hf.ne_zero uk]
    intro i j hij
    have := h i j hij
    rw [coeff_bmap] at this
    exact (map_eq_zero φ).mp this
  by_contra hcon
  push Not at hcon
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hf0 hgh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hf0 hgh
  rw [isUnit_iff_coeff _ hg0 uK, isUnit_iff_coeff _ hh0 uK] at hcon
  push Not at hcon
  obtain ⟨⟨i, j, hij, hgij⟩, i', j', hij', hhij⟩ := hcon
  -- the coefficients of the factors generate a finitely generated subalgebra
  let cs : K[X][X] → Finset K := fun p => p.support.biUnion fun i => (p.coeff i).support.image
    fun j => (p.coeff i).coeff j
  have hcs : ∀ (p : K[X][X]) (T : Finset K), cs p ⊆ T → ∃ q : (Algebra.adjoin 𝕜 (T : Set K))[X][X],
      bmap (algebraMap (Algebra.adjoin 𝕜 (T : Set K)) K) q = p := by
    intro p T hT
    have h1 : p ∈ lifts (mapRingHom (algebraMap (Algebra.adjoin 𝕜 (T : Set K)) K)) := by
      rw [lifts_iff_coeff_lifts]
      intro i
      have h2 : p.coeff i ∈ lifts (algebraMap (Algebra.adjoin 𝕜 (T : Set K)) K) := by
        rw [lifts_iff_coeff_lifts]
        intro j
        by_cases h0 : (p.coeff i).coeff j = 0
        · exact ⟨0, by rw [h0, map_zero]⟩
        · refine ⟨⟨(p.coeff i).coeff j, Algebra.subset_adjoin (hT ?_)⟩, rfl⟩
          simp only [cs, Finset.mem_biUnion, Finset.mem_image, mem_support_iff]
          exact ⟨i, fun h => h0 (by rw [h, coeff_zero]), j, h0, rfl⟩
      obtain ⟨q, hq⟩ := (mem_lifts _).mp h2
      exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := (mem_lifts _).mp h1
    exact ⟨q, hq⟩
  set T := cs g ∪ cs h with hT
  let A := Algebra.adjoin 𝕜 (T : Set K)
  obtain ⟨g', hg'⟩ := hcs g T Finset.subset_union_left
  obtain ⟨h', hh'⟩ := hcs h T Finset.subset_union_right
  have hAinj : Function.Injective (algebraMap A K) := Subtype.val_injective
  have hAi : Function.Injective (bmap (algebraMap A K)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ hAinj)
  have : Algebra.FiniteType 𝕜 A :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset T)
  have hprod : bmap (algebraMap 𝕜 A) f = g' * h' := by
    apply hAi
    rw [bmap_bmap, bmap_mul, hg', hh', ← hgh]
    rfl
  have cg : (g'.coeff i).coeff j ≠ 0 := by
    intro h0; apply hgij; rw [← hg', coeff_bmap, h0, map_zero]
  have ch : (h'.coeff i').coeff j' ≠ 0 := by
    intro h0; apply hhij; rw [← hh', coeff_bmap, h0, map_zero]
  obtain ⟨ψ, hψ⟩ := exists_point (𝕜 := 𝕜) _ (mul_ne_zero cg ch)
  have hfac : f = bmap (ψ : A →+* 𝕜) g' * bmap (ψ : A →+* 𝕜) h' := by
    have := congrArg (bmap (ψ : A →+* 𝕜)) hprod
    rw [bmap_bmap, bmap_mul] at this
    have hid : (ψ : A →+* 𝕜).comp (algebraMap 𝕜 A) = RingHom.id 𝕜 := by ext r; simp
    rw [hid] at this
    rw [← this]; ext i j; simp
  rw [map_mul] at hψ
  have hg1 : bmap (ψ : A →+* 𝕜) g' ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfac; exact hf.ne_zero hfac
  have hh1 : bmap (ψ : A →+* 𝕜) h' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hf.ne_zero hfac
  rcases hf.isUnit_or_isUnit hfac with hu | hu
  · rw [isUnit_iff_coeff _ hg1 uk] at hu
    have := hu i j hij
    rw [coeff_bmap] at this
    exact left_ne_zero_of_mul hψ this
  · rw [isUnit_iff_coeff _ hh1 uk] at hu
    have := hu i' j' hij'
    rw [coeff_bmap] at this
    exact right_ne_zero_of_mul hψ this

/-- A polynomial vanishing at a root of an irreducible polynomial, with coefficients evaluated by an
injective homomorphism, is a multiple. -/
lemma dvd_of_common_root {D Ω : Type*} [CommRing D] [IsDomain D] [NormalizedGCDMonoid D] [Field Ω]
    (θ : D →+* Ω) (hθ : Function.Injective θ) {f g : D[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) {b : Ω} (h1 : eval₂ θ b f = 0) (h2 : eval₂ θ b g = 0) : f ∣ g := by
  let Fr := FractionRing D
  have hp : f.IsPrimitive := hf.isPrimitive hd
  by_contra hcon
  rw [hp.dvd_iff_fraction_map_dvd_fraction_map (K := Fr)] at hcon
  have hirr : Irreducible (f.map (algebraMap D Fr)) :=
    (hp.irreducible_iff_irreducible_map_fraction_map).mp hf
  obtain ⟨u, v, huv⟩ := (hirr.coprime_iff_not_dvd).mpr hcon
  let θ' : Fr →+* Ω := IsFractionRing.lift hθ
  have hθ' : θ'.comp (algebraMap D Fr) = θ := by
    ext d; exact IsFractionRing.lift_algebraMap hθ d
  have h3 := congrArg (eval₂ θ' b) huv
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_map, eval₂_map, hθ', h1, h2] at h3
  simp at h3

/-- `x` is transcendental over the image of `φ`, and the whole field is algebraic over the field
generated by this image and `x`. -/
structure Gen {K Ω : Type*} [Field K] [Field Ω] (φ : K →+* Ω) (x : Ω) : Prop where
  transc : ∀ p : K[X], eval₂ φ x p = 0 → p = 0
  alg : ∀ ω : Ω, ∃ P : K[X][X], P ≠ 0 ∧ eval₂ (eval₂RingHom φ x) ω P = 0

/-- An embedding of a domain into an algebraically closed field extends to algebraic extensions. -/
lemma exists_lift {R Ω N : Type*} [CommRing R] [IsDomain R] [Field Ω] [Field N] [IsAlgClosed N]
    (j₁ : R →+* Ω) (j₂ : R →+* N) (h1 : Function.Injective j₁) (h2 : Function.Injective j₂)
    (halg : ∀ ω : Ω, ∃ P : R[X], P ≠ 0 ∧ eval₂ j₁ ω P = 0) : ∃ Φ : Ω →+* N, Φ.comp j₁ = j₂ := by
  let _ : Algebra R Ω := j₁.toAlgebra
  let _ : Algebra R N := j₂.toAlgebra
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr h1
  have : FaithfulSMul R N := (faithfulSMul_iff_algebraMap_injective R N).mpr h2
  have : Algebra.IsAlgebraic R Ω := ⟨halg⟩
  let Φ : Ω →ₐ[R] N := IsAlgClosed.lift
  exact ⟨Φ, RingHom.ext fun r => Φ.commutes r⟩

/-- Generic points of an irreducible curve are related by a field embedding. -/
theorem exists_hom {K Ω N : Type*} [Field K] [Field Ω] [Field N] [IsAlgClosed N]
    (φ₁ : K →+* Ω) (φ₂ : K →+* N) {f : K[X][X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    {x b : Ω} {x' b' : N} (hx : Gen φ₁ x) (hx' : ∀ p : K[X], eval₂ φ₂ x' p = 0 → p = 0)
    (hb : eval₂ (eval₂RingHom φ₁ x) b f = 0) (hb' : eval₂ (eval₂RingHom φ₂ x') b' f = 0) :
    ∃ Φ : Ω →+* N, Φ.comp φ₁ = φ₂ ∧ Φ x = x' ∧ Φ b = b' := by
  classical
  let : NormalizationMonoid K[X] := Classical.choice inferInstance
  let : NormalizedGCDMonoid K[X] := Classical.choice inferInstance
  have i1 : Function.Injective (eval₂RingHom φ₁ x) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => hx.transc p hp
  have i2 : Function.Injective (eval₂RingHom φ₂ x') :=
    (injective_iff_map_eq_zero _).mpr fun p hp => hx' p hp
  obtain ⟨R, _, _, π, hπ, hker⟩ : ∃ (R : Type _) (_ : CommRing R) (_ : IsDomain R)
      (π : K[X][X] →+* R), Function.Surjective π ∧ ∀ g, π g = 0 ↔ f ∣ g := by
    have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
    exact ⟨K[X][X] ⧸ Ideal.span {f}, inferInstance, inferInstance, Ideal.Quotient.mk _,
      Ideal.Quotient.mk_surjective, fun g => by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]⟩
  let e1 : K[X][X] →+* Ω := eval₂RingHom (eval₂RingHom φ₁ x) b
  let e2 : K[X][X] →+* N := eval₂RingHom (eval₂RingHom φ₂ x') b'
  have k1 : ∀ a, e1 a = 0 ↔ f ∣ a := by
    refine fun a => ⟨fun h => dvd_of_common_root _ i1 hf hd hb h, ?_⟩
    rintro ⟨c, rfl⟩
    rw [map_mul]; change eval₂ _ _ f * _ = 0; rw [hb, zero_mul]
  have k2 : ∀ a, e2 a = 0 ↔ f ∣ a := by
    refine fun a => ⟨fun h => dvd_of_common_root _ i2 hf hd hb' h, ?_⟩
    rintro ⟨c, rfl⟩
    rw [map_mul]; change eval₂ _ _ f * _ = 0; rw [hb', zero_mul]
  have hk1 : RingHom.ker π ≤ RingHom.ker e1 := fun a ha => (k1 a).mpr ((hker a).mp ha)
  have hk2 : RingHom.ker π ≤ RingHom.ker e2 := fun a ha => (k2 a).mpr ((hker a).mp ha)
  let j1 : R →+* Ω := RingHom.liftOfSurjective π hπ ⟨e1, hk1⟩
  let j2 : R →+* N := RingHom.liftOfSurjective π hπ ⟨e2, hk2⟩
  have hj1 : ∀ p, j1 (π p) = e1 p := fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨e1, hk1⟩ p
  have hj2 : ∀ p, j2 (π p) = e2 p := fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨e2, hk2⟩ p
  have j1i : Function.Injective j1 := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨g, rfl⟩ := hπ r
    rw [hj1] at hr
    exact (hker g).mpr ((k1 g).mp hr)
  have j2i : Function.Injective j2 := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨g, rfl⟩ := hπ r
    rw [hj2] at hr
    exact (hker g).mpr ((k2 g).mp hr)
  have hex : ∃ Φ : Ω →+* N, Φ.comp j1 = j2 := by
    refine exists_lift j1 j2 j1i j2i fun ω => ?_
    obtain ⟨P, hP, hPω⟩ := hx.alg ω
    let c : K[X] →+* R := π.comp C
    have hc : j1.comp c = eval₂RingHom φ₁ x := by
      refine RingHom.ext fun p => ?_
      change j1 (π (C p)) = _
      rw [hj1]
      change eval₂ (eval₂RingHom φ₁ x) b (C p) = _
      rw [eval₂_C]
    have hci : Function.Injective c := by
      have : Function.Injective (j1.comp c) := by rw [hc]; exact i1
      exact Function.Injective.of_comp (f := j1) this
    refine ⟨P.map c, fun h0 => hP (Polynomial.map_injective c hci (by simpa using h0)), ?_⟩
    rw [eval₂_map, hc]; exact hPω
  obtain ⟨Φ, hΦ0⟩ := hex
  have hΦ : ∀ p : K[X][X], Φ (e1 p) = e2 p := fun p => by
    rw [← hj1, ← hj2, ← hΦ0]; rfl
  refine ⟨Φ, ?_, ?_, ?_⟩
  · ext r
    have := hΦ (C (C r))
    simpa [e1, e2] using this
  · have := hΦ (C X)
    simpa [e1, e2] using this
  · have := hΦ X
    simpa [e1, e2] using this

end Erdos104UnitCircles
