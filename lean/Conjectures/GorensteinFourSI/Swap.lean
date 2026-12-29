import Conjectures.GorensteinFourSI.Surface

/-!
# The exchange of two generic coordinates

The generic coordinates play symmetric roles: an automorphism that fixes the polynomials over the
ground field exchanges `X 1` and `X 2`. Hence the powers of these two forms have the same ranks.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form hilbertFunction)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol)

variable (K : Type*) [Field K]

/-- The exchange of the second and the third column of the generic matrix. -/
noncomputable def swapFr : Fr K ≃+* Fr K :=
  IsFractionRing.ringEquivOfRingEquiv (A := Par K) (B := Par K)
    (renameEquiv K ((Equiv.refl (Fin 4)).prodCongr (Equiv.swap (1 : Fin 4) 2))).toRingEquiv

/-- The exchange of `X 1` and `X 2` that fixes the polynomials over the ground field. -/
noncomputable def swapSf : Sf K ≃+* Sf K :=
  (mapEquiv (Fin 4) (swapFr K)).trans (renameEquiv (Fr K) (Equiv.swap (1 : Fin 4) 2)).toRingEquiv

variable {K}

theorem swapFr_algebraMap (a : Par K) : swapFr K (algebraMap (Par K) (Fr K) a) =
    algebraMap (Par K) (Fr K) (rename ((Equiv.refl (Fin 4)).prodCongr (Equiv.swap (1 : Fin 4) 2)) a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

theorem swapFr_const (c : K) : swapFr K (algebraMap K (Fr K) c) = algebraMap K (Fr K) c := by
  rw [IsScalarTower.algebraMap_apply K (Par K) (Fr K), swapFr_algebraMap, algebraMap_eq, rename_C]

theorem swapFr_gmat (k m : Fin 4) : swapFr K (gmat K k m) = gmat K k (Equiv.swap 1 2 m) := by
  rw [gmat_apply, swapFr_algebraMap, rename_X, gmat_apply]
  rfl

theorem swapSf_C (c : Fr K) : swapSf K (C c) = C (swapFr K c) := by
  change rename _ (map (swapFr K : Fr K →+* Fr K) (C c)) = _
  rw [map_C, rename_C]
  rfl

theorem swapSf_X (a : Fin 4) : swapSf K (X a) = X (Equiv.swap 1 2 a) := by
  change rename _ (map (swapFr K : Fr K →+* Fr K) (X a)) = _
  rw [map_X, rename_X]

theorem swapSf_smul (c : Fr K) (f : Sf K) : swapSf K (c • f) = swapFr K c • swapSf K f := by
  rw [smul_eq_C_mul, map_mul, swapSf_C, smul_eq_C_mul]

theorem swapSf_phi (u : MvPolynomial (Fin 4) K) : swapSf K (phi K u) = phi K u := by
  have h : (swapSf K : Sf K →+* Sf K).comp (phi K) = phi K := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun k => ?_
    · change swapSf K (phi K (C c)) = phi K (C c)
      rw [phi_C, swapSf_C, swapFr_const]
    · change swapSf K (phi K (X k)) = phi K (X k)
      rw [phi_X, map_sum]
      simp only [swapSf_smul, swapFr_gmat, swapSf_X]
      exact Equiv.sum_comp (Equiv.swap (1 : Fin 4) 2) fun m => gmat K k m • (X m : Sf K)
  exact RingHom.congr_fun h u

theorem swapSf_pol {n : ℕ} {f : Sf K} : swapSf K f ∈ Pol (Fin 4) (Fr K) n ↔
    f ∈ Pol (Fin 4) (Fr K) n := by
  change (rename (Equiv.swap (1 : Fin 4) 2) (map (swapFr K : Fr K →+* Fr K) f)).IsHomogeneous n ↔
    f.IsHomogeneous n
  rw [IsHomogeneous.rename_isHomogeneous_iff (Equiv.injective _)]
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have h1 := h.map ((swapFr K).symm : Fr K →+* Fr K)
  rw [map_map] at h1
  have h2 : ((swapFr K).symm : Fr K →+* Fr K).comp (swapFr K : Fr K →+* Fr K) = RingHom.id _ :=
    RingHom.ext fun x => (swapFr K).symm_apply_apply x
  rwa [h2, MvPolynomial.map_id] at h1

theorem lift_swapSf (Φ : Fun (Fin 4) K) (f : Sf K) :
    lift Φ (swapSf K f) = swapFr K (lift Φ f) := by
  have hf : f ∈ span (Fr K) (Set.range (phi K)) := by rw [span_phi]; exact mem_top
  refine span_induction (p := fun f _ => lift Φ (swapSf K f) = swapFr K (lift Φ f)) ?_
    (by simp only [map_zero]) (fun a b _ _ ha hb => by simp only [map_add, ha, hb])
    (fun c a _ ha => by
      rw [swapSf_smul, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, map_mul]) hf
  rintro _ ⟨u, rfl⟩
  rw [swapSf_phi, lift_phi, swapFr_const]

theorem swapSf_mem_gen {Φ : Fun (Fin 4) K} {f : Sf K} : swapSf K f ∈ gen Φ ↔ f ∈ gen Φ := by
  rw [mem_kerIdeal, mem_kerIdeal]
  constructor
  · intro h u
    have h1 := h (swapSf K u)
    rw [← map_mul, lift_swapSf] at h1
    exact (map_eq_zero_iff _ (swapFr K).injective).1 h1
  · intro h u
    have h1 := h ((swapSf K).symm u)
    have h2 := lift_swapSf Φ (f * (swapSf K).symm u)
    rwa [h1, map_zero, map_mul, RingEquiv.apply_symm_apply] at h2

theorem swapSf_mem_sup {Φ : Fun (Fin 4) K} {P : MvPolynomial (Fin 4) K} {f : Sf K} :
    swapSf K f ∈ gen Φ ⊔ Ideal.span {phi K P} ↔ f ∈ gen Φ ⊔ Ideal.span {phi K P} := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    refine Submodule.mem_sup.2 ⟨(swapSf K).symm a, ?_, (swapSf K).symm c * phi K P,
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), (swapSf K).injective ?_⟩
    · rw [← swapSf_mem_gen, RingEquiv.apply_symm_apply]
      exact ha
    · rw [map_add, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, swapSf_phi]
      exact hab
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, map_mul, swapSf_phi]
    exact add_mem (Ideal.mem_sup_left (swapSf_mem_gen.2 ha))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

/-- Corresponding spaces have the same dimension. -/
theorem finrank_eq_of_swap {A B : Submodule (Fr K) (Sf K)} (h : ∀ f, swapSf K f ∈ B ↔ f ∈ A) :
    finrank (Fr K) A = finrank (Fr K) B := by
  let j : A ≃+ B :=
    { toFun := fun f => ⟨swapSf K f, (h f).2 f.2⟩
      invFun := fun f => ⟨(swapSf K).symm f, (h _).1 (by rw [RingEquiv.apply_symm_apply]; exact f.2)⟩
      left_inv := fun f => Subtype.ext ((swapSf K).symm_apply_apply _)
      right_inv := fun f => Subtype.ext ((swapSf K).apply_symm_apply _)
      map_add' := fun f g => Subtype.ext (map_add (swapSf K) _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (swapFr K) j (swapFr K).bijective
    fun c f => Subtype.ext (swapSf_smul c f))

theorem finrank_mul_swap {W : Submodule (Fr K) (Sf K)} [FiniteDimensional (Fr K) W]
    {J : Ideal (Sf K)} (hW : ∀ f, swapSf K f ∈ W ↔ f ∈ W) (hJ : ∀ f, swapSf K f ∈ J ↔ f ∈ J)
    {Y Z : Sf K} (hYZ : swapSf K Y = Z) :
    finrank (Fr K) ((W.map (LinearMap.mulLeft (Fr K) Y)).map (quo J)) =
      finrank (Fr K) ((W.map (LinearMap.mulLeft (Fr K) Z)).map (quo J)) := by
  have hM : ∀ f, swapSf K f ∈ W.map (LinearMap.mulLeft (Fr K) Z) ↔
      f ∈ W.map (LinearMap.mulLeft (Fr K) Y) := by
    intro f
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨(swapSf K).symm w, (hW _).1 ?_, (swapSf K).injective ?_⟩
      · rw [RingEquiv.apply_symm_apply]
        exact hw
      · change swapSf K (Y * (swapSf K).symm w) = _
        rw [map_mul, hYZ, RingEquiv.apply_symm_apply]
        exact h
    · rintro ⟨w, hw, rfl⟩
      refine ⟨swapSf K w, (hW w).2 hw, ?_⟩
      change Z * swapSf K w = swapSf K (Y * w)
      rw [map_mul, hYZ]
  have h1 := finrank_quo_add J (W.map (LinearMap.mulLeft (Fr K) Y))
  have h2 := finrank_quo_add J (W.map (LinearMap.mulLeft (Fr K) Z))
  have h3 := finrank_eq_of_swap hM
  have h4 := finrank_eq_of_swap (A := W.map (LinearMap.mulLeft (Fr K) Y) ⊓
    J.restrictScalars (Fr K)) (B := W.map (LinearMap.mulLeft (Fr K) Z) ⊓
    J.restrictScalars (Fr K)) fun f => and_congr (hM f) (hJ f)
  exact Nat.add_right_cancel ((congrArg (_ + ·) h4).symm.trans (h1.trans (h3.trans h2.symm)))

/-- The powers of `X 1` and `X 2` have the same ranks on the elements killed by `X 3`. -/
theorem finrank_pow_swap (Φ : Fun (Fin 4) K) (P : MvPolynomial (Fin 4) K) (n u : ℕ) :
    finrank (Fr K) (((killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) n).map
      (LinearMap.mulLeft (Fr K) (X 1 ^ u))).map (quo (gen Φ ⊔ Ideal.span {phi K P}))) =
    finrank (Fr K) (((killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) n).map
      (LinearMap.mulLeft (Fr K) (X 2 ^ u))).map (quo (gen Φ ⊔ Ideal.span {phi K P}))) := by
  have : FiniteDimensional (Fr K) (killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) n) :=
    finiteDimensional_of_le (killed_le _ _ _)
  have hs3 : swapSf K (X 3) = X 3 := swapSf_X 3
  refine finrank_mul_swap (fun f => ?_) (fun f => swapSf_mem_sup) (by rw [map_pow, swapSf_X]; rfl)
  rw [mem_killed, mem_killed, swapSf_pol]
  refine and_congr_right fun _ => ?_
  have h := swapSf_mem_sup (Φ := Φ) (P := P) (f := X 3 * f)
  rwa [map_mul, hs3] at h

end GorensteinFourSI
