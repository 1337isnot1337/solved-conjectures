import Conjectures.Erdos104UnitCircles.Derive
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Derivations that kill a subfield and preserve another
-/

open Polynomial

namespace Erdos104UnitCircles

variable {𝕜 N : Type*} [Field 𝕜] [CharZero 𝕜] [Field N] [Algebra 𝕜 N]

/-- A derivation that maps a subfield into a larger one preserves the elements of the larger field that
are algebraic over the smaller one. -/
lemma der_mem_of_algebraic {𝕜 N : Type*} [Field 𝕜] [CharZero 𝕜] [Field N] [Algebra 𝕜 N]
    (d : Derivation 𝕜 N N) {K W : Subfield N} (hKW : K ≤ W)
    (hd : ∀ r ∈ K, d r ∈ W) {ω : N} (hω : ω ∈ W) (halg : IsAlgebraic K ω) : d ω ∈ W := by
  have hK : ∀ p : K[X], eval₂ (algebraMap K N) ω p ∈ W := fun p => by
    rw [eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hKW (p.coeff i).2) (pow_mem hω _)
  have key : ∀ p : K[X], ∃ r ∈ W, d (eval₂ (algebraMap K N) ω p)
      = r + eval₂ (algebraMap K N) ω (derivative p) * d ω := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨r, hr, h1⟩ := hp
      obtain ⟨s, hs, h2⟩ := hq
      refine ⟨r + s, add_mem hr hs, ?_⟩
      rw [eval₂_add, map_add, h1, h2, derivative_add, eval₂_add]; ring
    | monomial n c =>
      refine ⟨ω ^ n * d (algebraMap K N c), mul_mem (pow_mem hω _) (hd _ c.2), ?_⟩
      rw [eval₂_monomial, derivative_monomial, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap 𝕜 N).injective
  have : CharZero K := (algebraMap K N).charZero
  have h2 := halg.isIntegral
  have h4 : eval₂ (algebraMap K N) ω (minpoly K ω) = 0 := minpoly.aeval _ _
  have h5 : eval₂ (algebraMap K N) ω (derivative (minpoly K ω)) ≠ 0 :=
    (minpoly.irreducible h2).separable.aeval_derivative_ne_zero h4
  obtain ⟨r, hr, h3⟩ := key (minpoly K ω)
  rw [h4, map_zero] at h3
  have : d ω = -r / eval₂ (algebraMap K N) ω (derivative (minpoly K ω)) := by
    rw [eq_div_iff h5]; linear_combination -h3
  rw [this]
  exact div_mem (neg_mem hr) (hK _)

/-- A derivation with prescribed values on a transcendence basis. -/
lemma exists_der_basis {F N : Type*} [Field F] [CharZero F] [Field N] [Algebra F N] {B : Set N}
    (hB : IsTranscendenceBasis F ((↑) : B → N)) (v : B → N) :
    ∃ d : Derivation F N N, ∀ b : B, d b = v b := by
  let A := MvPolynomial B F
  let θ : A →ₐ[F] N := MvPolynomial.aeval ((↑) : B → N)
  have hθ : Function.Injective θ := hB.1
  let _ : Algebra A N := θ.toRingHom.toAlgebra
  have : IsScalarTower F A N := IsScalarTower.of_algebraMap_eq fun r => (θ.commutes r).symm
  have : FaithfulSMul A N := (faithfulSMul_iff_algebraMap_injective A N).mpr hθ
  let K := FractionRing A
  let _ : Algebra K N := FractionRing.liftAlgebra A N
  have : IsScalarTower A K N := FractionRing.isScalarTower_liftAlgebra A N
  have : Algebra.IsAlgebraic A N := by
    have h1 := hB.isAlgebraic
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp, hpx⟩ := h1.isAlgebraic x
    let ψ : A ≃ₐ[F] Algebra.adjoin F (Set.range ((↑) : B → N)) := hB.1.aevalEquiv
    have hψ : ∀ a, ((ψ a : Algebra.adjoin F (Set.range ((↑) : B → N))) : N) = θ a := fun a =>
      hB.1.algebraMap_aevalEquiv a
    refine ⟨p.map (ψ.symm : _ →+* A), (Polynomial.map_ne_zero_iff ψ.symm.injective).mpr hp, ?_⟩
    rw [aeval_def, eval₂_map]
    rw [aeval_def] at hpx
    rw [← hpx]
    congr 1
    ext y
    change θ (ψ.symm y) = _
    rw [← hψ, AlgEquiv.apply_symm_apply]; rfl
  have : Algebra.IsAlgebraic K N := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := A) x).extendScalars
    (IsFractionRing.injective A K)⟩
  obtain ⟨d, hd⟩ := exists_derivation F A K (k := N) (MvPolynomial.mkDerivation F v)
  refine ⟨d, fun b => ?_⟩
  have h1 := hd (MvPolynomial.X b)
  rw [MvPolynomial.mkDerivation_X] at h1
  rw [← h1]
  congr 1
  exact (MvPolynomial.aeval_X _ b).symm

/-- There is a derivation that kills the algebraic closure of `S`, kills one element outside the
algebraic closure of `T`, moves a given element of the closure of `T` and preserves that closure. -/
theorem exists_der {𝕜 N : Type*} [Field 𝕜] [CharZero 𝕜] [Field N] [Algebra 𝕜 N] {S T : Set N}
    (hST : S ⊆ acl 𝕜 T) {x u : N} (hx : x ∈ acl 𝕜 T) (hxS : x ∉ acl 𝕜 S) (hu : u ∉ acl 𝕜 T) :
    ∃ d : Derivation 𝕜 N N, (∀ s ∈ acl 𝕜 S, d s = 0) ∧ d u = 0 ∧ d x ≠ 0 ∧
      ∀ ω ∈ acl 𝕜 T, d ω ∈ acl 𝕜 T := by
  classical
  let F := acl 𝕜 S
  have hF : ∀ r : F, (r : N) ∈ acl 𝕜 T := fun r => acl_le hST r.2
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap 𝕜 F).injective
  have hadj : ∀ U : Set N, U ⊆ acl 𝕜 T → ∀ y ∈ Algebra.adjoin F U, y ∈ acl 𝕜 T := by
    intro U hU y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact hU hy
    | algebraMap r => exact hF r
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have halg : ∀ U : Set N, U ⊆ acl 𝕜 T → ∀ y, IsAlgebraic (Algebra.adjoin F U) y → y ∈ acl 𝕜 T := by
    rintro U hU y ⟨p, hp, hpy⟩
    refine mem_acl_of_root (p.map (algebraMap _ N))
      ((Polynomial.map_ne_zero_iff Subtype.val_injective).mpr hp) (fun i => ?_)
      (by rw [eval_map]; exact hpy)
    rw [coeff_map]; exact hadj U hU _ (p.coeff i).2
  have hx0 : Transcendental F x := fun h => hxS (by
    obtain ⟨p, hp, hpx⟩ := h
    refine mem_acl_of_root (p.map (algebraMap F N))
      ((Polynomial.map_ne_zero_iff (algebraMap F N).injective).mpr hp) (fun i => ?_)
      (by rw [eval_map]; exact hpx)
    rw [coeff_map]; exact (p.coeff i).2)
  have hx1 : AlgebraicIndepOn F id ({x} : Set N) :=
    (algebraicIndependent_unique_type_iff (ι := ({x} : Set N))).mpr hx0
  obtain ⟨B, hxB, ⟨hB, hBT⟩, hmax⟩ := exists_maximal_algebraicIndependent {x} (acl 𝕜 T : Set N)
    (Set.singleton_subset_iff.mpr hx) hx1
  have hTB : ∀ ω ∈ acl 𝕜 T, IsAlgebraic (Algebra.adjoin F B) ω := by
    intro ω hω
    by_contra hcon
    have h1 : AlgebraicIndepOn F id (insert ω B) := hB.insert (by rw [Set.image_id]; exact hcon)
    have h2 := hmax ⟨h1, Set.insert_subset hω hBT⟩ (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact hcon (isAlgebraic_algebraMap (⟨ω, Algebra.subset_adjoin h2⟩ : Algebra.adjoin F B))
  have huB : AlgebraicIndepOn F id (insert u B) := hB.insert (by
    rw [Set.image_id]; exact fun h => hu (halg B hBT u h))
  have hne : u ∉ B := fun h => hu (hBT h)
  have hxB' : x ∈ B := hxB rfl
  obtain ⟨B', hBB', hB'⟩ := exists_isTranscendenceBasis_superset huB
  obtain ⟨d, hd⟩ := exists_der_basis hB' fun b => if (b : N) = x then 1 else 0
  have hdB : ∀ y ∈ B, d y = if y = x then 1 else 0 := fun y hy =>
    hd ⟨y, hBB' (Set.mem_insert_of_mem _ hy)⟩
  refine ⟨d.restrictScalars 𝕜, fun s hs => d.map_algebraMap (⟨s, hs⟩ : F), ?_, ?_, fun ω hω => ?_⟩
  · refine (hd ⟨u, hBB' (Set.mem_insert _ _)⟩).trans (ite_eq_right fun h => hne ?_)
    have h' : u = x := h
    rw [h']; exact hxB'
  · have h1 : d x = 1 := (hdB x hxB').trans (ite_eq_left rfl)
    change d x ≠ 0
    rw [h1]; exact one_ne_zero
  · let K : Subfield N := (IntermediateField.adjoin F B).toSubfield
    have hmemK : ∀ r ∈ IntermediateField.adjoin F B, r ∈ acl 𝕜 T ∧ d r ∈ acl 𝕜 T := by
      intro r hr
      induction hr using IntermediateField.adjoin_induction with
      | mem y hy =>
        refine ⟨hBT hy, ?_⟩
        rw [hdB y hy]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
      | algebraMap r => exact ⟨hF r, by rw [d.map_algebraMap]; exact zero_mem _⟩
      | add a b _ _ ha hb => exact ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
      | inv a _ ha =>
        refine ⟨inv_mem ha.1, ?_⟩
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (inv_mem ha.1) 2)) ha.2
      | mul a b _ _ ha hb =>
        refine ⟨mul_mem ha.1 hb.1, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)
    refine der_mem_of_algebraic (d.restrictScalars 𝕜) (K := K) (W := (acl 𝕜 T).toSubfield)
      (fun r hr => (hmemK r hr).1) (fun r hr => (hmemK r hr).2) hω ?_
    obtain ⟨p, hp, hpx⟩ := hTB ω hω
    let ι : Algebra.adjoin F B →+* K :=
      { toFun := fun r => ⟨r, IntermediateField.algebra_adjoin_le_adjoin F B r.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hι : Function.Injective ι := fun a b h => Subtype.ext (congrArg (fun r : K => (r : N)) h)
    refine ⟨p.map ι, (Polynomial.map_ne_zero_iff hι).mpr hp, ?_⟩
    rw [aeval_def, eval₂_map]
    exact hpx

end Erdos104UnitCircles
