import Conjectures.ZanelloLevelFirstHalf.Count
import Conjectures.ZanelloLevelInterval.ChangeVars
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Lemma 1

Over an infinite field a linear change of coordinates makes a nonzero form monic in the first
variable. This gives the common factor of Lemma 1 without a condition on the coordinates.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol pol_eq_span map_mem_pol)

variable {K : Type*} [Field K]

/-- An automorphism of the polynomial ring that comes from a linear change of coordinates. -/
structure IsLinearChange (ψ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K) : Prop where
  linear : ∀ j, ψ (X j) ∈ Pol (Fin 3) K 1
  linear_symm : ∀ j, ψ.symm (X j) ∈ Pol (Fin 3) K 1

variable {ψ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K}

theorem IsLinearChange.symm (h : IsLinearChange ψ) : IsLinearChange ψ.symm :=
  ⟨h.linear_symm, by simpa using h.linear⟩

theorem IsLinearChange.mem (h : IsLinearChange ψ) {j : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f ∈ Pol (Fin 3) K j) : ψ f ∈ Pol (Fin 3) K j :=
  map_mem_pol (φ := ψ.toAlgHom) h.linear hf

/-- The change `x_0 ↦ v_0 x_0`, `x_j ↦ x_j + v_j x_0` for `j = 1, 2`. -/
noncomputable def shear (v : Fin 3 → K) (h : v 0 ≠ 0) :
    MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K :=
  AlgEquiv.ofAlgHom (aeval ![C (v 0) * X 0, X 1 + C (v 1) * X 0, X 2 + C (v 2) * X 0])
    (aeval ![C (v 0)⁻¹ * X 0, X 1 - C (v 1 * (v 0)⁻¹) * X 0, X 2 - C (v 2 * (v 0)⁻¹) * X 0])
    (by
      have h1 : (C (v 0) * C (v 0)⁻¹ : MvPolynomial (Fin 3) K) = 1 := by
        rw [← C_mul, mul_inv_cancel₀ h, C_1]
      refine algHom_ext fun j => ?_
      fin_cases j
      · simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
        simp [algebraMap_eq]
        linear_combination X 0 * h1
      · simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
        simp [algebraMap_eq]
        linear_combination (-(C (v 1)) * X 0) * h1
      · simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
        simp [algebraMap_eq]
        linear_combination (-(C (v 2)) * X 0) * h1)
    (by
      have h1 : (C (v 0) * C (v 0)⁻¹ : MvPolynomial (Fin 3) K) = 1 := by
        rw [← C_mul, mul_inv_cancel₀ h, C_1]
      refine algHom_ext fun j => ?_
      fin_cases j
      · simp [← mul_assoc, h1]
      · simp [algebraMap_eq]
        ring
      · simp [algebraMap_eq]
        ring)

theorem isLinearChange_shear (v : Fin 3 → K) (h : v 0 ≠ 0) : IsLinearChange (shear v h) := by
  have h1 : ∀ (c : K) (j : Fin 3), C c * X j ∈ Pol (Fin 3) K 1 := fun c j => by
    rw [← smul_eq_C_mul]
    exact smul_mem _ _ (isHomogeneous_X K j)
  constructor
  · intro j
    change aeval _ (X j) ∈ _
    rw [aeval_X]
    fin_cases j
    · exact h1 _ _
    · exact add_mem (isHomogeneous_X K _) (h1 _ _)
    · exact add_mem (isHomogeneous_X K _) (h1 _ _)
  · intro j
    change aeval _ (X j) ∈ _
    rw [aeval_X]
    fin_cases j
    · exact h1 _ _
    · exact sub_mem (isHomogeneous_X K _) (h1 _ _)
    · exact sub_mem (isHomogeneous_X K _) (h1 _ _)

/-- Over an infinite field a nonzero form of positive degree does not vanish at `(1, 0, 0)` after a
suitable change of coordinates. -/
theorem exists_change [Infinite K] {d : ℕ} (hd : 1 ≤ d) {q : MvPolynomial (Fin 3) K}
    (hq : q ∈ Pol (Fin 3) K d) (h0 : q ≠ 0) :
    ∃ ψ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K, IsLinearChange ψ ∧
      eval e₀ (ψ q) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, eval v q ≠ 0 := by
    by_contra! h
    exact h0 (MvPolynomial.funext fun v => by rw [h, map_zero])
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    obtain rfl : v = 0 := _root_.funext h
    apply hv
    rw [eval_zero, constantCoeff_eq]
    exact IsHomogeneous.coeff_eq_zero hq (by simp; omega)
  let τ := Equiv.swap 0 k
  have hk' : (v ∘ τ) 0 ≠ 0 := by simpa [τ] using hk
  let ψ := (renameEquiv K τ).trans (shear (v ∘ τ) hk')
  have hψX : ∀ j, ψ (X j) = shear (v ∘ τ) hk' (X (τ j)) := fun j => by simp [ψ]
  refine ⟨ψ, ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · rw [hψX]
    exact (isLinearChange_shear _ hk').linear _
  · have h1 := (isLinearChange_shear _ hk').linear_symm j
    change (renameEquiv K τ).symm ((shear (v ∘ τ) hk').symm (X j)) ∈ _
    exact map_mem_pol (φ := (renameEquiv K τ).symm.toAlgHom)
      (fun i => by simpa using isHomogeneous_X K _) h1
  · have h1 : ((aeval (R := K) e₀).comp ψ.toAlgHom : MvPolynomial (Fin 3) K →ₐ[K] K) =
        aeval v := by
      refine algHom_ext fun j => ?_
      change aeval e₀ (ψ (X j)) = _
      rw [hψX, aeval_X]
      have h2 : ∀ l, aeval (R := K) e₀ (shear (v ∘ τ) hk' (X l)) = (v ∘ τ) l := by
        intro l
        change aeval e₀ (aeval _ (X l)) = _
        rw [aeval_X]
        fin_cases l <;> simp [e₀]
      rw [h2, Function.comp_apply, Equiv.swap_apply_self]
    have h2 := DFunLike.congr_fun h1 q
    change eval e₀ (ψ q) = eval v q at h2
    rwa [h2]

/-- A form is a multiple of a power of the first coordinate modulo the other two coordinates. -/
theorem IsLinearChange.reduce (h : IsLinearChange ψ) (m : ℕ) (g : MvPolynomial (Fin 3) K)
    (hg : g ∈ Pol (Fin 3) K m) : ∃ c : K, g - c • ψ (X 0) ^ m ∈ Ideal.span {ψ (X 1), ψ (X 2)} := by
  have h1 : ∀ g ∈ Pol (Fin 3) K m, ∃ c : K,
      g - c • X 0 ^ m ∈ Ideal.span {(X 1 : MvPolynomial (Fin 3) K), X 2} := by
    intro g hg
    rw [pol_eq_span] at hg
    induction hg using span_induction with
    | mem g hg =>
      obtain ⟨⟨e, he⟩, rfl⟩ := hg
      by_cases h2 : ∃ j : Fin 3, j ≠ 0 ∧ e j ≠ 0
      · obtain ⟨j, hj, hej⟩ := h2
        refine ⟨0, ?_⟩
        rw [zero_smul, sub_zero]
        have h3 : (X j : MvPolynomial (Fin 3) K) ∣ monomial e 1 := X_dvd_monomial.2 (Or.inr hej)
        refine Ideal.mem_of_dvd _ h3 (Ideal.subset_span ?_)
        fin_cases j
        · exact absurd rfl hj
        · exact Or.inl rfl
        · exact Or.inr rfl
      · push Not at h2
        refine ⟨1, ?_⟩
        have h3 : e = Finsupp.single 0 m := by
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, h2 1 (by decide), h2 2 (by decide)] at he
          ext j
          fin_cases j
          · simpa using he
          · simpa using h2 1 (by decide)
          · simpa using h2 2 (by decide)
        change monomial e (1 : K) - _ ∈ _
        rw [h3, one_smul, X_pow_eq_monomial, sub_self]
        exact zero_mem _
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      refine ⟨a + b, ?_⟩
      have := add_mem ha hb
      rwa [sub_add_sub_comm, ← add_smul] at this
    | smul c g _ hg =>
      obtain ⟨a, ha⟩ := hg
      refine ⟨c * a, ?_⟩
      rw [mul_smul, ← smul_sub, smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ ha
  obtain ⟨c, hc⟩ := h1 _ (h.symm.mem hg)
  refine ⟨c, ?_⟩
  have h2 := Ideal.mem_map_of_mem ψ.toRingEquiv.toRingHom hc
  rw [Ideal.map_span, Set.image_pair] at h2
  have h3 : ψ (ψ.symm g - c • X 0 ^ m) = g - c • ψ (X 0) ^ m := by
    rw [map_sub, AlgEquiv.apply_symm_apply, map_smul, map_pow]
  rw [← h3]
  exact h2

/-- **Lemma 1** for all systems of coordinates. The forms of degree `i` in `J` lie in the sum of the
multiples of a form `p` of degree `s` and a space `H` with
`2 dim H ≤ N_i - 2 N_(i-s) + N_(i-2s)`. -/
theorem exists_factor_of_changes [Infinite K] {J : Ideal (MvPolynomial (Fin 3) K)} {i : ℕ}
    (hne : piece J i ≠ ⊥)
    (hgrow : finrank K (Pol (Fin 3) K i) + finrank K (piece J (i + 1)) <
      finrank K (Pol (Fin 3) K (i + 1)) + finrank K (piece J i))
    (hkill : ∀ ψ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K, IsLinearChange ψ →
      ∀ l < i, ∀ f ∈ Pol (Fin 3) K l, ψ (X 1) * f ∈ J → ψ (X 2) * f ∈ J → f ∈ J) :
    ∃ (p : MvPolynomial (Fin 3) K) (s : ℕ) (H : Submodule K (MvPolynomial (Fin 3) K)),
      1 ≤ s ∧ s ≤ i ∧ p ≠ 0 ∧ p ∈ Pol (Fin 3) K s ∧ FiniteDimensional K H ∧
      piece J i ≤ multiples p ⊔ H ∧
      2 * (2 * finrank K H) + 2 * ((i - s + 1) * (i - s + 2)) ≤
        (i + 1) * (i + 2) + if 2 * s ≤ i then (i - 2 * s + 1) * (i - 2 * s + 2) else 0 := by
  classical
  have hex : ∃ d, piece J d ≠ ⊥ := ⟨i, hne⟩
  set d := Nat.find hex
  have hdi : d ≤ i := Nat.find_min' hex hne
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).1 (Nat.find_spec hex)
  have hd : 1 ≤ d := by
    by_contra! h
    have hq' : q ∈ Pol (Fin 3) K 0 := by
      have := hq.1
      rwa [show Nat.find hex = 0 by omega] at this
    rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at hq'
    have hJ : J = ⊤ := by
      refine Ideal.eq_top_of_isUnit_mem J hq.2 ?_
      rw [hq']
      refine (isUnit_iff_ne_zero.2 fun h0 => hq0 ?_).map C
      rw [hq', h0, C_0]
    have h1 : ∀ b, piece J b = Pol (Fin 3) K b := fun b => by
      rw [piece, hJ, restrictScalars_top, inf_top_eq]
    rw [h1, h1] at hgrow
    omega
  obtain ⟨ψ, hψ, hψq⟩ := exists_change hd hq.1 hq0
  let J' := J.comap ψ.symm.toRingEquiv.toRingHom
  have hJ' : ∀ f, f ∈ J' ↔ ψ.symm f ∈ J := fun f => Iff.rfl
  have hpiece : ∀ b, piece J' b = (piece J b).map ψ.toLinearMap := by
    intro b
    ext f
    constructor
    · intro hf
      exact ⟨ψ.symm f, ⟨hψ.symm.mem hf.1, hf.2⟩, ψ.apply_symm_apply f⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨hψ.mem hg.1, (hJ' _).2 ?_⟩
      change ψ.symm (ψ g) ∈ J
      rw [ψ.symm_apply_apply]
      exact hg.2
  have hdim : ∀ b, finrank K (piece J' b) = finrank K (piece J b) := fun b => by
    rw [hpiece]
    exact (equivMapOfInjective ψ.toLinearMap ψ.injective _).finrank_eq.symm
  set c := eval e₀ (ψ q)
  have hset : Setting J' i d (c⁻¹ • ψ q) := by
    refine ⟨hd, hdi, fun b hb => ?_, ?_, ?_, fun l hl f hf h1 h2 => ?_, ?_⟩
    · rw [hpiece, not_not.1 (Nat.find_min hex hb), Submodule.map_bot]
    · rw [hpiece]
      exact smul_mem _ _ (mem_map_of_mem hq)
    · rw [smul_eval, inv_mul_cancel₀ hψq]
    · rw [hJ', map_mul] at h1 h2
      exact hkill ψ.symm hψ.symm l hl _ (hψ.symm.mem hf) h1 h2
    · rw [diff_succ, hdim, hdim]
      have h1 := two_mul_finrank_pol (K := K) i
      have h2 := two_mul_finrank_pol (K := K) (i + 1)
      push_cast
      nlinarith
  obtain ⟨p, s, H, h1, h2, h3, h4, h5, h6, h7⟩ := hset.exists_factor_count
  refine ⟨ψ.symm p, s, H.map ψ.symm.toLinearMap, h1, h2, ?_, hψ.symm.mem h4, inferInstance,
    fun f hf => ?_, ?_⟩
  · exact fun h0 => h3 (ψ.symm.injective (h0.trans (map_zero _).symm))
  · have h8 : ψ f ∈ piece J' i := by rw [hpiece]; exact mem_map_of_mem hf
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.1 (h6 h8)
    have h9 : f = ψ.symm a + ψ.symm b := by
      rw [← map_add, hab, ψ.symm_apply_apply]
    rw [h9]
    exact add_mem (mem_sup_left (mem_multiples.2 (map_dvd ψ.symm (mem_multiples.1 ha))))
      (mem_sup_right (mem_map_of_mem (f := ψ.symm.toLinearMap) hb))
  · rwa [(equivMapOfInjective ψ.symm.toLinearMap ψ.symm.injective H).finrank_eq.symm]

end ZanelloLevelFirstHalf
