import Conjectures.GorensteinFourSI.General

/-!
# Many fixed forms are killed by the generic linear form

After a failure of the growth bound, the forms over the ground field that are killed by a general
linear form over the ground field are mostly fixed forms. This is transferred to the generic
linear form.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form hilbertFunction)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol)

variable {K : Type*} [Field K]

/-- Slow growth under the quadrics of a linear form, for spaces of vectors in any vector space over
the rational functions. -/
theorem two_mul_finrank_le_of_quad' {N : Type*} [AddCommGroup N] [Module (Fr K) N] [Module K N]
    [IsScalarTower K (Fr K) N] {P Q : Submodule K N}
    [FiniteDimensional K P] [FiniteDimensional K Q] {l : Fin 4 → K} (hl : l 0 ≠ 0)
    (hP : ∀ k, ∀ p ∈ P, quad l k • p ∈ Q) {g : ℕ} (hg : finrank K Q ≤ finrank K P + g) :
    2 * finrank K P ≤ g * (g - 1) := by
  let N' : Submodule (Fr K) N := span (Fr K) ((P ⊔ Q : Submodule K N) : Set N)
  have hfin : FiniteDimensional (Fr K) N' := by
    obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional (P ⊔ Q)).2 inferInstance
    have h1 : N' = span (Fr K) (s : Set N) := by
      simp only [N']
      rw [← hs, Submodule.span_span_of_tower]
    rw [h1]
    infer_instance
  let ι : N' →ₗ[K] N := N'.subtype.restrictScalars K
  have hι : Function.Injective ι := N'.injective_subtype
  have hmap : ∀ S : Submodule K N, S ≤ P ⊔ Q → (S.comap ι).map ι = S := by
    intro S hS
    refine Submodule.map_comap_eq_of_le fun x hx => ?_
    exact ⟨⟨x, subset_span (hS hx)⟩, rfl⟩
  have hdim : ∀ S : Submodule K N, S ≤ P ⊔ Q → finrank K (S.comap ι) = finrank K S := by
    intro S hS
    rw [(equivMapOfInjective ι hι _).finrank_eq, hmap S hS]
  have hfd : ∀ S : Submodule K N, S ≤ P ⊔ Q → FiniteDimensional K S →
      FiniteDimensional K (S.comap ι) := by
    intro S hS h
    have h1 : FiniteDimensional K ((S.comap ι).map ι) := by rwa [hmap S hS]
    exact (equivMapOfInjective ι hι (S.comap ι)).symm.finiteDimensional
  have := hfd P le_sup_left inferInstance
  have := hfd Q le_sup_right inferInstance
  have h := two_mul_finrank_le_of_quad (N := N') (P := P.comap ι) (Q := Q.comap ι) hl
    (fun k p hp => hP k p hp) (g := g) (by rwa [hdim P le_sup_left, hdim Q le_sup_right])
  rwa [hdim P le_sup_left] at h

/-- A point at which finitely many conditions hold. -/
theorem exists_eval_ne_zero [Infinite K] {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0) :
    ∃ p : σ → K, eval p Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun x => by rw [h, map_zero])

variable {Φ : Fun (Fin 4) K} {e i q b r : ℕ} {R : Multiset ℕ}

theorem lineMap_smul (c : K) (f : MvPolynomial (Fin 4) K) :
    lineMap K (c • f) = c • lineMap K f := by
  have h : lineMap K (C c) = C (algebraMap K (Fr K) c) := by
    rw [lineMap_apply, phi_C, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  rw [smul_eq_C_mul, map_mul, h, ← smul_eq_C_mul, algebraMap_smul]

/-- The restriction to the general line as a linear map over the ground field. -/
noncomputable def lineLin (K : Type*) [Field K] :
    MvPolynomial (Fin 4) K →ₗ[K] MvPolynomial (Fin 2) (Fr K) where
  toFun := lineMap K
  map_add' := map_add _
  map_smul' := lineMap_smul

/-- The coefficients of the restriction of a linear form to the general line. -/
noncomputable def lineCoeff (l : Fin 4 → K) (a : Fin 4) : Fr K :=
  ∑ m, algebraMap K (Fr K) (l m) * gmat K m a

theorem lineMap_linForm (l : Fin 4 → K) :
    lineMap K (linForm l) = lineCoeff l 0 • X 0 + lineCoeff l 1 • X 1 := by
  rw [linForm, map_sum, lineCoeff, lineCoeff, Finset.sum_smul, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lineMap_smul, lineMap_X, smul_add, ← algebraMap_smul (Fr K) (l m) (gmat K m 0 • _),
    ← algebraMap_smul (Fr K) (l m) (gmat K m 1 • _), smul_smul, smul_smul]

theorem quad_eq (l : Fin 4 → K) (k : Fin 4) :
    quad l k = gmat K k 0 * lineCoeff l 1 - gmat K k 1 * lineCoeff l 0 := by
  rw [quad, quadPar, map_sub, map_mul, map_mul, map_sum, map_sum, lineCoeff, lineCoeff, gmat_apply,
    gmat_apply]
  simp only [map_mul, gmat_apply, IsScalarTower.algebraMap_apply K (Par K) (Fr K)]
  rfl

theorem lineCoeff_ne_zero {l : Fin 4 → K} (hl : l 0 ≠ 0) (a : Fin 4) : lineCoeff l a ≠ 0 := by
  have h1 : lineCoeff l a = algebraMap (Par K) (Fr K) (∑ m, C (l m) * X (m, a)) := by
    rw [lineCoeff, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, gmat_apply, IsScalarTower.algebraMap_apply K (Par K) (Fr K)]
    rfl
  rw [h1]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h => hl ?_
  have h2 := congrArg (eval fun p : Fin 4 × Fin 4 => if p.1 = 0 then (1 : K) else 0) h
  simpa using h2

/-- The multiplication on the line, for a form that a linear form over the ground field multiplies
into the equations. -/
theorem quad_smul {l : Fin 4 → K} {w : MvPolynomial (Fin 4) K}
    (hw : lineMap K (linForm l * w) ∈ lineForms (gen Φ) i) (k : Fin 4) :
    quad l k • (lineForms (gen Φ) i).mkQ (X 0 * lineMap K w) =
      lineCoeff l 1 • (lineForms (gen Φ) i).mkQ (lineMap K (X k * w)) := by
  rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, mkQ_apply, Quotient.mk_eq_zero]
  have h1 : quad l k • (X 0 * lineMap K w) - lineCoeff l 1 • lineMap K (X k * w) =
      -(gmat K k 1) • lineMap K (linForm l * w) := by
    rw [map_mul, map_mul, lineMap_X, lineMap_linForm, quad_eq]
    simp only [smul_eq_C_mul, map_sub, map_mul, map_neg]
    ring
  rw [h1]
  exact smul_mem _ _ hw

/-- **Slow growth of the forms killed by a linear form over the ground field.** -/
theorem finrank_killed_le_fixed (hi : 1 ≤ i) {l l' : Fin 4 → K} (hl : l 0 ≠ 0)
    (htwo : ∀ w ∈ Pol (Fin 4) K (i - 1), linForm l * w ∈ kerIdeal Φ → linForm l' * w ∈ kerIdeal Φ →
      w ∈ kerIdeal Φ) {s g : ℕ}
    (h1 : s ≤ finrank K ((killed (kerIdeal Φ) (linForm l) (i - 1)).map (quo (kerIdeal Φ))))
    (h2 : finrank K ((killed (kerIdeal Φ) (linForm l) i).map (quo (kerIdeal Φ))) ≤ s + g) :
    2 * s ≤ 2 * finrank K ((fixedForms Φ i ⊓ ((kerIdeal Φ).restrictScalars K).comap
      (LinearMap.mulLeft K (linForm l))).map (quo (kerIdeal Φ))) + g * (g - 1) := by
  set I := kerIdeal Φ
  set U := lineForms (gen Φ) i
  set W := killed I (linForm l) (i - 1)
  set Z := killed I (linForm l) i
  set W₀ := fixedForms Φ i ⊓ (I.restrictScalars K).comap (LinearMap.mulLeft K (linForm l))
  have hii : i - 1 + 1 = i := by omega
  have hWfd : FiniteDimensional K W := finiteDimensional_of_le (killed_le _ _ _)
  have hZfd : FiniteDimensional K Z := finiteDimensional_of_le (killed_le _ _ _)
  have hW₀W : W₀ ≤ W := fun f hf => mem_killed.2 ⟨hf.1.1, hf.2⟩
  have hW₀fd : FiniteDimensional K W₀ := finiteDimensional_of_le hW₀W
  have hpart : ∀ {f}, f ∈ Pol (Fin 4) K i → f ∈ I → lineMap K f ∈ U := fun hf hf' =>
    lineMap_mem_lineForms ⟨hf, hf'⟩
  have hmulpol : ∀ {f g}, f ∈ Pol (Fin 4) K 1 → g ∈ Pol (Fin 4) K (i - 1) →
      f * g ∈ Pol (Fin 4) K i := by
    intro f g hf hg
    have := mul_mem_pol hf hg
    rwa [add_comm, hii] at this
  let α : MvPolynomial (Fin 4) K →ₗ[K] MvPolynomial (Fin 2) (Fr K) ⧸ U :=
    (U.mkQ.restrictScalars K).comp ((LinearMap.mulLeft K (X 0)).comp (lineLin K))
  let β : MvPolynomial (Fin 4) K →ₗ[K] MvPolynomial (Fin 2) (Fr K) ⧸ U :=
    (((lineCoeff l 1) • U.mkQ).restrictScalars K).comp (lineLin K)
  have hα : ∀ w, α w = U.mkQ (X 0 * lineMap K w) := fun w => rfl
  have hβ : ∀ w, β w = lineCoeff l 1 • U.mkQ (lineMap K w) := fun w => rfl
  have hc1 : lineCoeff l 1 ≠ 0 := lineCoeff_ne_zero hl 1
  have hαβ : ∀ w ∈ W, ∀ k, quad l k • α w = β (X k * w) := by
    intro w hw k
    rw [hα, hβ]
    exact quad_smul (hpart (hmulpol (linForm_mem l) (mem_killed.1 hw).1) (mem_killed.1 hw).2) k
  -- the kernel of the first map consists of the fixed forms
  have hkerα : W ⊓ LinearMap.ker α = W₀ := by
    ext w
    constructor
    · rintro ⟨hw, h⟩
      have hw' := mem_killed.1 hw
      refine ⟨⟨hw'.1, fun k => ?_⟩, hw'.2⟩
      have h3 := hαβ w hw k
      rw [LinearMap.mem_ker.1 h, smul_zero, hβ] at h3
      have h4 := (smul_eq_zero.1 h3.symm).resolve_left hc1
      rwa [mkQ_apply, Quotient.mk_eq_zero] at h4
    · rintro ⟨hw, h⟩
      refine ⟨hW₀W ⟨hw, h⟩, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hα, mkQ_apply, Quotient.mk_eq_zero]
      have h4 : (X 0 : MvPolynomial (Fin 2) (Fr K)) = ∑ k, (gmat K)⁻¹ 0 k • lineMap K (X k) := by
        have h5 := congrArg (lineRestr K) (X_eq_sum_phi (K := K) 0)
        rw [map_sum] at h5
        simp only [map_smul, ← lineMap_apply] at h5
        rw [← h5]
        simp [restr]
      rw [h4, Finset.sum_mul]
      refine sum_mem fun k _ => ?_
      rw [smul_mul_assoc, ← map_mul]
      exact smul_mem _ _ (hw.2 k)
  -- the kernel of the second map contains the ideal and a multiple of the fixed forms
  have hkerβ : (W₀.map (LinearMap.mulLeft K (linForm l'))) ⊔ part I i ≤
      Z ⊓ LinearMap.ker β := by
    refine sup_le ?_ fun f hf => ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨mem_killed.2 ⟨hmulpol (linForm_mem l') hw.1.1, ?_⟩, ?_⟩
      · change linForm l * (linForm l' * w) ∈ I
        rw [mul_left_comm]
        exact I.mul_mem_left _ hw.2
      · rw [SetLike.mem_coe, LinearMap.mem_ker, hβ]
        refine smul_eq_zero_of_right _ ?_
        rw [mkQ_apply, Quotient.mk_eq_zero]
        change lineMap K (linForm l' * w) ∈ U
        rw [linForm, Finset.sum_mul, map_sum]
        refine sum_mem fun k _ => ?_
        rw [smul_mul_assoc, lineMap_smul, ← algebraMap_smul (Fr K)]
        exact smul_mem _ _ (hw.1.2 k)
    · refine ⟨mem_killed.2 ⟨hf.1, I.mul_mem_left _ hf.2⟩, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hβ]
      refine smul_eq_zero_of_right _ ?_
      rw [mkQ_apply, Quotient.mk_eq_zero]
      exact hpart hf.1 hf.2
  have hW₀I : part I (i - 1) ≤ W₀ := by
    intro f hf
    exact ⟨⟨hf.1, fun k => hpart (hmulpol (isHomogeneous_X K k) hf.1) (I.mul_mem_left _ hf.2)⟩,
      I.mul_mem_left _ hf.2⟩
  have hpartfd : FiniteDimensional K (part I i) := finiteDimensional_of_le inf_le_left
  -- dimensions
  have d1 := finrank_map_add W α
  have d2 := finrank_map_add Z β
  have d3 := finrank_quo_add I W
  have d4 := finrank_quo_add I W₀
  have d5 := finrank_quo_add I Z
  rw [hkerα] at d1
  have e1 : W ⊓ I.restrictScalars K = part I (i - 1) :=
    le_antisymm (fun f hf => ⟨(mem_killed.1 hf.1).1, hf.2⟩) fun f hf => ⟨hW₀W (hW₀I hf), hf.2⟩
  have e2 : W₀ ⊓ I.restrictScalars K = part I (i - 1) :=
    le_antisymm (fun f hf => ⟨hf.1.1.1, hf.2⟩) fun f hf => ⟨hW₀I hf, hf.2⟩
  have e3 : Z ⊓ I.restrictScalars K = part I i :=
    le_antisymm (fun f hf => ⟨(mem_killed.1 hf.1).1, hf.2⟩) fun f hf =>
      ⟨mem_killed.2 ⟨hf.1, I.mul_mem_left _ hf.2⟩, hf.2⟩
  rw [e1] at d3
  rw [e2] at d4
  rw [e3] at d5
  have d6 : finrank K (W₀.map (quo I)) + finrank K (part I i) ≤
      finrank K ↥(Z ⊓ LinearMap.ker β) := by
    refine le_trans ?_ (finrank_mono hkerβ)
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq
      (W₀.map (LinearMap.mulLeft K (linForm l'))) (part I i)
    have h4 := finrank_map_add W₀ (LinearMap.mulLeft K (linForm l'))
    -- products in the ideal come from the ideal
    have h5 := finrank_map_add (W₀ ⊓ I.restrictScalars K) (LinearMap.mulLeft K (linForm l'))
    have h6 : W₀ ⊓ LinearMap.ker (LinearMap.mulLeft K (linForm l')) =
        W₀ ⊓ I.restrictScalars K ⊓ LinearMap.ker (LinearMap.mulLeft K (linForm l')) := by
      refine le_antisymm (fun f hf => ⟨⟨hf.1, htwo f hf.1.1.1 hf.1.2 ?_⟩, hf.2⟩) fun f hf =>
        ⟨hf.1.1, hf.2⟩
      have h7 : linForm l' * f = 0 := hf.2
      rw [h7]
      exact I.zero_mem
    have h7 : W₀.map (LinearMap.mulLeft K (linForm l')) ⊓ part I i ≤
        (W₀ ⊓ I.restrictScalars K).map (LinearMap.mulLeft K (linForm l')) := by
      rintro _ ⟨⟨w, hw, rfl⟩, h8⟩
      exact ⟨w, ⟨hw, htwo w hw.1.1 hw.2 h8.2⟩, rfl⟩
    have h8 := finrank_mono h7
    rw [h6] at h4
    rw [e2] at h4 h5 h8
    omega
  have key := two_mul_finrank_le_of_quad' (P := W.map α) (Q := Z.map β) hl (fun k p hp => by
    obtain ⟨w, hw, rfl⟩ := hp
    rw [hαβ w hw k]
    refine ⟨X k * w, mem_killed.2 ⟨hmulpol (isHomogeneous_X K k) (mem_killed.1 hw).1, ?_⟩, rfl⟩
    rw [mul_left_comm]
    exact I.mul_mem_left _ (mem_killed.1 hw).2) (g := g) (by omega)
  omega

/-- The forms spanned by fixed forms that the generic linear form multiplies into the ideal. -/
noncomputable def fixedKernel (Φ : Fun (Fin 4) K) (i : ℕ) : Submodule (Fr K) (Sf K) :=
  fixedSpace Φ i ⊓ ((gen Φ).restrictScalars (Fr K)).comap (LinearMap.mulLeft (Fr K) (X 3))

/-- **Many fixed forms are killed by the generic linear form.** -/
theorem LongRow.two_mul_sect_le [Infinite K] (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e)
    (h0 : Φ ≠ 0) (hL : LongRow Φ e i q b r R) (hie : 2 * (i + 1) ≤ e) :
    2 * sect Φ (e + 1 - i) ≤
      2 * finrank (Fr K) ((fixedKernel Φ i).map (quo (gen Φ))) + r * (r - 1) := by
  have hi : 1 ≤ i := by have := hL.le_degree; omega
  obtain ⟨QA, hQA, hA⟩ := exists_rank_le hΦ (n := i) (m := e - i - 1) (by omega)
    (le_refl (Pol (Fin 4) K i))
  obtain ⟨QB, hQB, hB⟩ := exists_rank_le hΦ (n := i - 1) (m := e - i) (by omega)
    (M := fixedForms Φ i) (fun f hf => hf.1)
  obtain ⟨Q, hQ, hC⟩ := hK _ _ (kerIdeal_isGorenstein hΦ h0)
  have hinj : Function.Injective fun k : Fin 4 => ((0 : Fin 2), k) := fun a b h =>
    (Prod.ext_iff.1 h).2
  obtain ⟨p, hp⟩ := exists_eval_ne_zero (Q := Q * rename (fun k : Fin 4 => ((0 : Fin 2), k))
    (QA * (QB * X 0))) (mul_ne_zero hQ ((map_ne_zero_iff _ (rename_injective _ hinj)).2
      (mul_ne_zero hQA (mul_ne_zero hQB (X_ne_zero 0)))))
  rw [map_mul, eval_rename, map_mul, map_mul, eval_X] at hp
  set l : Fin 4 → K := p ∘ fun k : Fin 4 => ((0 : Fin 2), k)
  let l' : Fin 4 → K := fun k => p (1, k)
  have hp1 := left_ne_zero_of_mul hp
  have hp2 := right_ne_zero_of_mul hp
  have hA' := hA l (left_ne_zero_of_mul hp2)
  have hB' := hB l (left_ne_zero_of_mul (right_ne_zero_of_mul hp2))
  have hl : l 0 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hp2)
  have htwo : ∀ w ∈ Pol (Fin 4) K (i - 1), linForm l * w ∈ kerIdeal Φ →
      linForm l' * w ∈ kerIdeal Φ → w ∈ kerIdeal Φ := by
    intro w hw h1 h2
    exact mem_of_two hΦ (Nat.add_sub_cancel' (by omega : i - 1 ≤ e))
      (hC (fun t k => p (t, k)) hp1 (e - (i - 1)) (by omega)) hw h1 h2
  -- the kernels of the two linear forms on all forms
  have hker : ∀ n, finrank K ((killed (kerIdeal Φ) (linForm l) n).map (quo (kerIdeal Φ))) +
      finrank K (((Pol (Fin 4) K n).map (LinearMap.mulLeft K (linForm l))).map
        (quo (kerIdeal Φ))) = hilbertFunction (kerIdeal Φ) n := fun n =>
    finrank_kernel_add_rank (Pol (Fin 4) K n) (linForm l) fun f _ hf => Ideal.mul_mem_left _ _ hf
  have hker' : ∀ n, finrank (Fr K) ((killed (gen Φ) (X 3) n).map (quo (gen Φ))) +
      finrank (Fr K) (((span (Fr K) (phi K '' (Pol (Fin 4) K n : Set (MvPolynomial (Fin 4) K)))).map
        (LinearMap.mulLeft (Fr K) (X 3))).map (quo (gen Φ))) =
      hilbertFunction (kerIdeal Φ) n := by
    intro n
    rw [← pol_eq_span_phi, ← hilbertFunction_gen hΦ]
    exact finrank_kernel_add_rank (Pol (Fin 4) (Fr K) n) (X 3) fun f _ hf =>
      Ideal.mul_mem_left _ _ hf
  have h1 := hker (i - 1)
  have h2 := hker' (i - 1)
  have h3 := rank_le_generic hΦ (n := i - 1) (m := e - i) (by omega)
    (le_refl (Pol (Fin 4) K (i - 1))) hl
  have h4 := hker i
  have h5 := hker' i
  rw [finrank_killed hΦ (show e + 1 - i + (i - 1) = e by omega)] at h2
  rw [finrank_killed hΦ (show e - i + i = e by omega)] at h5
  change sect Φ (e + 1 - i) + _ = _ at h2
  change sect Φ (e - i) + _ = _ at h5
  have hdrop := hL.drop
  have h6 := finrank_killed_le_fixed (Φ := Φ) hi hl htwo (s := sect Φ (e + 1 - i)) (g := r)
    (by omega) (by omega)
  -- the transfer of the fixed forms
  have hV : FiniteDimensional K (fixedForms Φ i) :=
    finiteDimensional_of_le (fun f hf => hf.1 : fixedForms Φ i ≤ Pol (Fin 4) K (i - 1))
  have hV' : FiniteDimensional (Fr K) (fixedSpace Φ i) := finiteDimensional_of_le fixedSpace_le
  have h7 := finrank_kernel_add_rank (J := kerIdeal Φ) (fixedForms Φ i) (linForm l) fun f _ hf =>
    Ideal.mul_mem_left _ _ hf
  have h8 := finrank_kernel_add_rank (J := gen Φ) (fixedSpace Φ i) (X 3) fun f _ hf =>
    Ideal.mul_mem_left _ _ hf
  have h9 := finrank_quo_le_generic hΦ (n := i - 1) (m := e - (i - 1)) (by omega)
    (M := fixedForms Φ i) (fun f hf => hf.1)
  have key : ∀ {x y z : ℕ}, z = finrank (Fr K) ((fixedSpace Φ i).map (quo (gen Φ))) →
      y = finrank (Fr K) (((fixedSpace Φ i).map (LinearMap.mulLeft (Fr K) (X 3))).map
        (quo (gen Φ))) → x + y = z →
      finrank K ((fixedForms Φ i ⊓ ((kerIdeal Φ).restrictScalars K).comap
        (LinearMap.mulLeft K (linForm l))).map (quo (kerIdeal Φ))) ≤ x := by
    rintro x _ _ rfl rfl h10
    exact Nat.le_of_add_le_add_right (h7.le.trans (h9.trans (h10.ge.trans
      (Nat.add_le_add_left hB' x))))
  exact h6.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (key rfl rfl h8)) _)

end GorensteinFourSI
