import Conjectures.Erdos104UnitCircles.Pairs
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Derivations of fields
-/

open Polynomial TensorProduct

namespace Erdos104UnitCircles

universe u

/-- A derivation of a domain extends to every algebraic extension of its field of fractions. -/
lemma exists_derivation (𝕜 A K : Type*) {k : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [IsDomain A]
    [Algebra 𝕜 A] [Field K] [Algebra A K] [Algebra 𝕜 K] [IsScalarTower 𝕜 A K]
    [IsFractionRing A K] [Field k] [Algebra K k] [Algebra A k] [IsScalarTower A K k]
    [Algebra 𝕜 k] [IsScalarTower 𝕜 A k] [Algebra.IsAlgebraic K k]
    (D₀ : Derivation 𝕜 A k) :
    ∃ δ : Derivation 𝕜 k k, ∀ a, δ (algebraMap A k a) = D₀ a := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  have h1 : Algebra.FormallyEtale A K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have h2 : Algebra.FormallyEtale K k := Algebra.FormallyEtale.of_isSeparable K k
  have h3 : Algebra.FormallyEtale A k := Algebra.FormallyEtale.comp A K k
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale 𝕜 A k
  let L : k ⊗[A] Ω[A⁄𝕜] →ₗ[k] k := LinearMap.liftBaseChange k D₀.liftKaehlerDifferential
  refine ⟨(L.comp E.symm.toLinearMap).compDer (KaehlerDifferential.D 𝕜 k), fun a => ?_⟩
  change L (E.symm (KaehlerDifferential.D 𝕜 k (algebraMap A k a))) = D₀ a
  have h4 : E (1 ⊗ₜ KaehlerDifferential.D 𝕜 A a) = KaehlerDifferential.D 𝕜 k (algebraMap A k a) := by
    simp [E]
  rw [← h4, LinearEquiv.symm_apply_apply]
  simp [L]

/-- The chain rule for a polynomial whose coefficients are killed by a derivation. -/
lemma der_eval₂ {𝕜 R S : Type*} [CommRing 𝕜] [CommRing R] [CommRing S] [Algebra 𝕜 S] (φ : R →+* S)
    (d : Derivation 𝕜 S S) (h : ∀ r, d (φ r) = 0) (x : S) (p : R[X]) :
    d (eval₂ φ x p) = eval₂ φ x (derivative p) * d x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, derivative_add, eval₂_add, add_mul]
  | monomial n c =>
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial, Derivation.leibniz, h,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

/-- The chain rule for a polynomial in two variables. -/
lemma der_ev {𝕜 S : Type*} [CommRing 𝕜] [CommRing S] [Algebra 𝕜 S] (d : Derivation 𝕜 S S)
    (a b : S) (f : 𝕜[X][X]) :
    d (ev (algebraMap 𝕜 S) a b f)
      = ev (algebraMap 𝕜 S) b a (derivative (Bivariate.swap f)) * d a
        + ev (algebraMap 𝕜 S) a b (derivative f) * d b := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [ev, map_add, eval₂_add] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n p =>
    have h1 : Bivariate.swap (monomial n p) = p.map C * C (X ^ n) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Bivariate.swap_C, Bivariate.swap_Y, map_pow]
    have h2 : (eval₂RingHom (algebraMap 𝕜 S) b).comp C = algebraMap 𝕜 S := by ext r; simp
    have h3 := der_eval₂ (algebraMap 𝕜 S) d (fun r => d.map_algebraMap r) a p
    rw [h1, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map, ev, ev, ev,
      eval₂_mul, eval₂_map, h2, eval₂_C, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [coe_eval₂RingHom, smul_eq_mul, nsmul_eq_mul, eval₂_mul, eval₂_natCast, eval₂_pow,
      eval₂_X, h3]
    ring

/-- A derivation that kills a set kills its algebraic closure. -/
lemma der_acl {𝕜 Ω : Type*} [Field 𝕜] [CharZero 𝕜] [Field Ω] [Algebra 𝕜 Ω]
    (d : Derivation 𝕜 Ω Ω) {S : Set Ω} (hS : ∀ s ∈ S, d s = 0) {ω : Ω} (hω : ω ∈ acl 𝕜 S) :
    d ω = 0 := by
  have h1 : ∀ t ∈ IntermediateField.adjoin 𝕜 S, d t = 0 := by
    intro t ht
    induction ht using IntermediateField.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap r => exact d.map_algebraMap r
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have h2 := (mem_acl.mp hω).isIntegral
  have h3 := der_eval₂ (algebraMap (IntermediateField.adjoin 𝕜 S) Ω) d (fun r => h1 _ r.2) ω
    (minpoly (IntermediateField.adjoin 𝕜 S) ω)
  have h4 : eval₂ (algebraMap (IntermediateField.adjoin 𝕜 S) Ω) ω
      (minpoly (IntermediateField.adjoin 𝕜 S) ω) = 0 := minpoly.aeval _ _
  rw [h4, map_zero] at h3
  have : CharZero (IntermediateField.adjoin 𝕜 S) :=
    charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  have h5 : eval₂ (algebraMap (IntermediateField.adjoin 𝕜 S) Ω) ω
      (derivative (minpoly (IntermediateField.adjoin 𝕜 S) ω)) ≠ 0 :=
    (minpoly.irreducible h2).separable.aeval_derivative_ne_zero h4
  exact (mul_eq_zero.mp h3.symm).resolve_left h5

/-- There is an algebraically closed field with a nonzero derivation whose constants are exactly
the ground field. -/
lemma exists_diff_field (𝕜 : Type u) [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : Algebra 𝕜 k) (δ : Derivation 𝕜 k k),
      (∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) ∧ ∃ x, δ x ≠ 0 := by
  let K := FractionRing 𝕜[X]
  let k := AlgebraicClosure K
  obtain ⟨δ, hδ⟩ := exists_derivation 𝕜 𝕜[X] K (k := k) (Polynomial.mkDerivation 𝕜 (1 : k))
  refine ⟨k, inferInstance, inferInstance, inferInstance, δ, fun y => ⟨fun h => ?_, fun h =>
    der_acl δ (S := ∅) (fun s hs => hs.elim) h⟩, algebraMap 𝕜[X] k X, by rw [hδ]; simp⟩
  by_contra hy
  set x : k := algebraMap 𝕜[X] k X
  have hx : δ x = 1 := by rw [hδ]; simp
  have hyx : y ∈ acl 𝕜 {x} := by
    obtain ⟨p, hp, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) y
    refine mem_acl_of_root (p.map (algebraMap K k))
      ((Polynomial.map_ne_zero_iff (algebraMap K k).injective).mpr hp) (fun i => ?_)
      (by rw [eval_map]; exact hpy)
    rw [coeff_map]
    obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := 𝕜[X]) (p.coeff i)
    have h1 : ∀ r : 𝕜[X], algebraMap K k (algebraMap 𝕜[X] K r) ∈ acl 𝕜 {x} := by
      intro r
      have : algebraMap K k (algebraMap 𝕜[X] K r) = eval₂ (algebraMap 𝕜 k) x r := by
        rw [← IsScalarTower.algebraMap_apply 𝕜[X] K k]
        conv_lhs => rw [← aeval_X_left_apply r, ← aeval_algebraMap_apply]
        rfl
      rw [this]
      exact poly_mem_acl (mem_acl_self x) r
    rw [← hrs, map_div₀]
    exact div_mem (h1 r) (h1 s)
  have := der_acl δ (by simpa using h) (exchange_one hyx hy)
  rw [hx] at this
  exact one_ne_zero this

end Erdos104UnitCircles
