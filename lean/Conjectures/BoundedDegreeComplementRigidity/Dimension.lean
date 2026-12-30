import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz

/-!
# Dimension and generic points

The dimension of a set `X` of complex points is the Krull dimension of the ring of polynomial
functions on `X`, that is, of `ℂ[x] ⧸ I(X)`.  This is the dimension of the Zariski closure of `X`.
Noether normalization compares it with the transcendence degree of points.

* `le_dim`: a point of the closure of `X` in a domain, with `t` algebraically independent
  polynomial values, gives `t ≤ dim X`.
* `exists_generic_point`: there is a point of `X` in a field `κ` over `ℂ` with `dim X`
  algebraically independent coordinates.
-/

open Finset MvPolynomial

namespace BoundedDegreeComplementRigidity

universe u

theorem ringKrullDim_eq_of_integral {k A : Type*} [Field k] [CommRing A] {s : ℕ}
    (g : MvPolynomial (Fin s) k →+* A) (hg : Function.Injective g) (hi : g.IsIntegral) :
    ringKrullDim A = s := by
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hi⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  have h0 : ringKrullDim (MvPolynomial (Fin s) k) = s := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  rw [← h0]
  refine le_antisymm ?_ ?_
  · refine Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin s) k) A)) fun P Q hPQ => ?_
    obtain ⟨h1, x, hx, hx'⟩ := IsConcreteLE.lt_iff_le_and_exists.1
      (show P.asIdeal < Q.asIdeal from hPQ)
    exact Ideal.under_lt_under_of_integral_mem_sdiff h1 ⟨hx, hx'⟩ (Algebra.IsIntegral.isIntegral x)
  · refine iSup_le fun l => ?_
    obtain ⟨⟨P, hP, hP'⟩⟩ := Ideal.nonempty_primesOver (S := A) l.head.asIdeal
    obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

variable {σ : Type u} [Finite σ]

/-- Noether normalization of the ring of functions, with polynomials as parameters. -/
theorem exists_parameters {k : Type*} [Field k] {I : Ideal (MvPolynomial σ k)} (hI : I ≠ ⊤) :
    ∃ (s : ℕ) (y : Fin s → MvPolynomial σ k), ringKrullDim (MvPolynomial σ k ⧸ I) = s ∧
      (∀ f : MvPolynomial (Fin s) k, f ≠ 0 → aeval y f ∉ I) ∧
      (aeval (R := k) fun i => Ideal.Quotient.mk I (y i)).IsIntegral := by
  have : Nontrivial (MvPolynomial σ k ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  obtain ⟨s, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k (MvPolynomial σ k ⧸ I)
  choose y hy using fun i => Ideal.Quotient.mk_surjective (I := I) (g (X i))
  have hgy : g = aeval (R := k) fun i => Ideal.Quotient.mk I (y i) := by
    ext i; rw [aeval_X, hy]
  refine ⟨s, y, ringKrullDim_eq_of_integral g.toRingHom hg hi, fun f hf hfI => hf (hg ?_), ?_⟩
  · rw [map_zero, hgy]
    have h1 := Ideal.Quotient.eq_zero_iff_mem.2 hfI
    have h2 : Ideal.Quotient.mk I (aeval y f) =
        aeval (R := k) (fun i => Ideal.Quotient.mk I (y i)) f := by
      have := (MvPolynomial.comp_aeval_apply (R := k) (f := y) (Ideal.Quotient.mkₐ k I) f)
      exact this
    rw [← h2, h1]
  · rw [← hgy]; exact hi

/-- A lower bound for the dimension. -/
theorem le_dim {k : Type*} [Field k] {I : Ideal (MvPolynomial σ k)} {D : Type*} [CommRing D]
    [IsDomain D] [Algebra k D] (φ : MvPolynomial σ k →ₐ[k] D) (hφ : ∀ p ∈ I, φ p = 0) {t : ℕ}
    {z : Fin t → D} (hz : ∀ i, z i ∈ φ.range) (hind : AlgebraicIndependent k z) :
    (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ I) := by
  have hI : I ≠ ⊤ := fun h => one_ne_zero (α := D) (by
    rw [← map_one φ]; exact hφ 1 (h ▸ Submodule.mem_top))
  obtain ⟨s, y, h1, -, h3⟩ := exists_parameters hI
  rw [h1]
  let ψ : (MvPolynomial σ k ⧸ I) →ₐ[k] D := Ideal.Quotient.liftₐ I φ hφ
  have hψ : ∀ p, ψ (Ideal.Quotient.mk I p) = φ p := fun p => rfl
  let ψ' := ψ.rangeRestrict
  have hsurj : Function.Surjective ψ' := ψ.rangeRestrict_surjective
  let S : Set ψ.range := Set.range fun i => ψ' (Ideal.Quotient.mk I (y i))
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k S) ψ.range := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj b
    refine IsIntegral.isAlgebraic ?_
    obtain ⟨p, hp, hpa⟩ := h3 a
    let γ : MvPolynomial (Fin s) k →ₐ[k] Algebra.adjoin k S :=
      aeval fun i => ⟨ψ' (Ideal.Quotient.mk I (y i)), Algebra.subset_adjoin ⟨i, rfl⟩⟩
    refine ⟨p.map γ.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have h4 : (algebraMap (Algebra.adjoin k S) ψ.range).comp γ.toRingHom =
        ψ'.toRingHom.comp (aeval (R := k) fun i => Ideal.Quotient.mk I (y i)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [γ]
      · simp [γ]
    rw [h4]
    exact (Polynomial.hom_eval₂ p _ ψ'.toRingHom a).symm.trans
      ((congrArg ψ' hpa).trans (map_zero _))
  have h4 : Algebra.trdeg k ψ.range ≤ s := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (s := S)).trans ?_
    have h5 := Cardinal.mk_range_le_lift (f := fun i => ψ' (Ideal.Quotient.mk I (y i)))
    simpa using h5
  have hz' : ∀ i, z i ∈ ψ.range := fun i => by
    obtain ⟨p, hp⟩ := hz i
    exact ⟨Ideal.Quotient.mk I p, hp⟩
  have h5 : AlgebraicIndependent k fun i => (⟨z i, hz' i⟩ : ψ.range) :=
    AlgebraicIndependent.of_comp ψ.range.val hind
  have h6 := h5.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.2 h4)
  have h7 : t ≤ s := by simpa using h6
  exact_mod_cast h7

/-- The dimension of a nonempty set is a natural number `s`, and the set has a point with `s`
algebraically independent coordinates in a field over `ℂ`.  The point satisfies all equations of the
set, and one of the given inequations if every point of the set satisfies one of them. -/
theorem exists_generic_point {X : Set (σ → ℂ)} (hX : X.Nonempty) {J : Type*} [Finite J]
    (δ : J → MvPolynomial σ ℂ) (hδ : ∀ w ∈ X, ∃ j, aeval w (δ j) ≠ 0) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra ℂ κ) (x : σ → κ) (E : Finset σ),
      ringKrullDim (MvPolynomial σ ℂ ⧸ vanishingIdeal ℂ X) = (#E : ℕ) ∧
      (∀ p ∈ vanishingIdeal ℂ X, aeval x p = 0) ∧ (∃ j, aeval x (δ j) ≠ 0) ∧
      AlgebraicIndependent ℂ (fun e : E => x e) ∧ Nonempty (κ →+* ℂ) := by
  classical
  have := Fintype.ofFinite J
  set I := vanishingIdeal ℂ X with hI
  have hItop : I ≠ ⊤ := by
    intro h
    obtain ⟨w, hw⟩ := hX
    have h1 : (1 : MvPolynomial σ ℂ) ∈ I := h ▸ Submodule.mem_top
    have := mem_vanishingIdeal_iff.1 h1 w hw
    simp at this
  obtain ⟨s, y, h1, h2, -⟩ := exists_parameters hItop
  -- one of the inequations is independent of the parameters
  obtain ⟨j, hj⟩ : ∃ j, ∀ f : MvPolynomial (Fin s) ℂ, f ≠ 0 → δ j * aeval y f ∉ I := by
    by_contra hcon
    push Not at hcon
    choose f hf hfI using hcon
    refine h2 (∏ j, f j) (Finset.prod_ne_zero_iff.2 fun j _ => hf j) ?_
    rw [mem_vanishingIdeal_iff]
    intro w hw
    obtain ⟨j, hj⟩ := hδ w hw
    have h3 := mem_vanishingIdeal_iff.1 (hfI j) w hw
    rw [map_mul] at h3
    rw [map_prod, map_prod]
    exact Finset.prod_eq_zero (mem_univ j) ((mul_eq_zero.1 h3).resolve_left hj)
  let M : Submonoid (MvPolynomial σ ℂ) :=
    { carrier := {p | ∃ (n : ℕ) (f : MvPolynomial (Fin s) ℂ), f ≠ 0 ∧ p = δ j ^ n * aeval y f}
      one_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨n, f, hf, rfl⟩ ⟨m, g, hg, rfl⟩
        exact ⟨n + m, f * g, mul_ne_zero hf hg, by rw [map_mul]; ring⟩ }
  obtain ⟨P, hP, hIP, hPM⟩ := Ideal.exists_le_prime_disjoint I M (by
    rw [Set.disjoint_right]
    rintro _ ⟨n, f, hf, rfl⟩ hmem
    refine hj f hf ?_
    rw [SetLike.mem_coe, hI, mem_vanishingIdeal_iff] at hmem
    rw [hI, mem_vanishingIdeal_iff]
    intro w hw
    have h3 := hmem w hw
    rw [map_mul, map_pow] at h3
    rw [map_mul]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [eq_zero_of_pow_eq_zero h4, zero_mul]
    · rw [h4, mul_zero])
  rw [Set.disjoint_right] at hPM
  let A := MvPolynomial σ ℂ ⧸ P
  let κ := FractionRing A
  let x : σ → κ := fun i => algebraMap A κ (Ideal.Quotient.mk P (MvPolynomial.X i))
  have hx : ∀ p, aeval x p = algebraMap A κ (Ideal.Quotient.mk P p) := by
    intro p
    have : aeval (R := ℂ) x = (IsScalarTower.toAlgHom ℂ A κ).comp (Ideal.Quotient.mkₐ ℂ P) := by
      ext i; simp [x]; rfl
    rw [this]; rfl
  have hinj : Function.Injective (algebraMap A κ) := IsFractionRing.injective A κ
  have hx0 : ∀ p, aeval x p = 0 ↔ p ∈ P := fun p => by
    rw [hx, map_eq_zero_iff _ hinj, Ideal.Quotient.eq_zero_iff_mem]
  -- the parameters are algebraically independent in `κ`
  have hyind : AlgebraicIndependent ℂ fun i => aeval x (y i) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    refine hPM ⟨0, f, hne, by rw [pow_zero, one_mul]⟩ ((hx0 _).1 ?_)
    rw [← hf]
    exact MvPolynomial.comp_aeval_apply (R := ℂ) (f := y) (aeval x) f
  -- a transcendence basis among the coordinates
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) κ := by
    have h3 : ∀ a : A, algebraMap A κ a ∈ Algebra.adjoin ℂ (Set.range x) := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← hx, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    refine ⟨fun b => ?_⟩
    obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective A b
    have hc0 : algebraMap A κ c ≠ 0 := fun h => nonZeroDivisors.ne_zero hc (hinj (by
      rw [h, map_zero]))
    refine ⟨Polynomial.C ⟨_, h3 c⟩ * Polynomial.X - Polynomial.C ⟨_, h3 a⟩, fun h => ?_, ?_⟩
    · have := congrArg (fun q => q.coeff 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at this
      exact hc0 (congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change algebraMap A κ c * _ - algebraMap A κ a = 0
      rw [mul_div_cancel₀ _ hc0, sub_self]
  obtain ⟨T, hTx, hT⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  have hT' : ∀ t : T, ∃ i, x i = t := fun t => hTx t.2
  choose e he using hT'
  have hTfin : Finite T := (Set.finite_range x).subset hTx
  have := Fintype.ofFinite T
  have heinj : Function.Injective e := fun a b h => Subtype.ext (by rw [← he, ← he, h])
  let E : Finset σ := univ.image e
  have hEcard : #E = Fintype.card T := by
    rw [card_image_of_injective _ heinj, card_univ]
  have hEind : AlgebraicIndependent ℂ fun i : E => x i := by
    have h3 : ∀ i : E, ∃ t : T, e t = i := fun i => by
      obtain ⟨t, -, ht⟩ := mem_image.1 i.2
      exact ⟨t, ht⟩
    choose g hg using h3
    have h4 : (fun i : E => x i) = ((↑) : T → κ) ∘ g := by
      funext i; rw [← hg i, he]; rfl
    rw [h4]
    exact hT.1.comp g fun a b h => Subtype.ext (by rw [← hg, ← hg, h])
  have hsE : ringKrullDim (MvPolynomial σ ℂ ⧸ I) = (#E : ℕ) := by
    refine le_antisymm ?_ ?_
    · rw [h1, hEcard]
      have h3 := hyind.lift_cardinalMk_le_trdeg
      rw [← hT.cardinalMk_eq_trdeg] at h3
      have h4 : s ≤ Fintype.card T := by simpa using h3
      exact_mod_cast h4
    · let ee := E.equivFin
      refine le_dim (aeval x) (fun p hp => (hx0 p).2 (hIP hp)) (z := fun i => x (ee.symm i))
        (fun i => ⟨MvPolynomial.X (ee.symm i).1, by simp⟩) ?_
      exact hEind.comp ee.symm ee.symm.injective
  refine ⟨κ, inferInstance, inferInstance, x, E, hsE, fun p hp => (hx0 p).2 (hIP hp),
    ⟨j, fun h => hPM ⟨1, 1, one_ne_zero, by simp⟩ ((hx0 _).1 h)⟩, hEind, ?_⟩
  -- the embedding into `ℂ`
  have hchar : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  have hchar' : CharZero (AlgebraicClosure κ) :=
    charZero_of_injective_algebraMap (algebraMap κ (AlgebraicClosure κ)).injective
  have hle : Cardinal.lift.{0} (Cardinal.mk (AlgebraicClosure κ)) ≤
      Cardinal.lift.{u} (Cardinal.mk ℂ) := by
    have hc := Cardinal.mk_complex
    have h3 : Cardinal.mk κ ≤ Cardinal.continuum := by
      have h4 : Cardinal.mk κ ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
        have : Cardinal.mk κ ≤ Cardinal.mk (A × A) := by
          refine Cardinal.mk_le_of_surjective
            (f := fun z : A × A => algebraMap A κ z.1 / algebraMap A κ z.2) fun b => ?_
          obtain ⟨a, c, -, h⟩ := IsFractionRing.div_surjective A b
          exact ⟨(a, c), h⟩
        refine this.trans ?_
        rw [Cardinal.mk_prod, Cardinal.lift_id]
        exact (Cardinal.mul_le_max _ _).trans (by simp)
      have h5 : Cardinal.mk A ≤ Cardinal.continuum := by
        refine (Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective).trans ?_
        refine MvPolynomial.cardinalMk_le_max_lift.trans ?_
        rw [hc]
        simp only [Cardinal.lift_continuum]
        refine max_le (max_le le_rfl ?_) Cardinal.aleph0_le_continuum
        exact ((Cardinal.lt_aleph0_of_finite _).le).trans Cardinal.aleph0_le_continuum
      exact h4.trans (max_le h5 Cardinal.aleph0_le_continuum)
    have h6 := Algebra.IsAlgebraic.cardinalMk_le_max κ (AlgebraicClosure κ)
    rw [hc]
    simp only [Cardinal.lift_continuum, Cardinal.lift_uzero]
    exact h6.trans (max_le h3 Cardinal.aleph0_le_continuum)
  have hge : Cardinal.lift.{u} (Cardinal.mk ℂ) ≤
      Cardinal.lift.{0} (Cardinal.mk (AlgebraicClosure κ)) :=
    Cardinal.lift_mk_le'.2 ⟨⟨fun z => algebraMap κ (AlgebraicClosure κ) (algebraMap ℂ κ z),
      (algebraMap κ (AlgebraicClosure κ)).injective.comp (algebraMap ℂ κ).injective⟩⟩
  obtain ⟨eq⟩ := Cardinal.lift_mk_eq'.1 (le_antisymm hge hle)
  have hunc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨ι⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (L := AlgebraicClosure κ) hunc ⟨eq⟩
  exact ⟨ι.symm.toRingHom.comp (algebraMap κ (AlgebraicClosure κ))⟩

end BoundedDegreeComplementRigidity
