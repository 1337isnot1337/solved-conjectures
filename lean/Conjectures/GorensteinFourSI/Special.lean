import Conjectures.GorensteinFourSI.Line

/-!
# Ranks of a general linear form

The rank of the multiplication by a linear form over the ground field, on a space of forms modulo a
Gorenstein ideal, is at most the rank of the generic linear form, with equality for a general
choice of the coefficients.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol)

section Minor

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A spanning set contains a basis, indexed by the dimension. -/
theorem exists_fin_independent (s : Set V) [FiniteDimensional F (span F s)] :
    ∃ b : Fin (finrank F (span F s)) → V, (∀ j, b j ∈ s) ∧ LinearIndependent F b ∧
      span F (Set.range b) = span F s := by
  obtain ⟨t, hts, ht, hli⟩ := exists_linearIndependent F s
  have hfin : FiniteDimensional F (span F t) := by rw [ht]; infer_instance
  have hrange : span F (Set.range ((↑) : t → V)) = span F s := by rw [Subtype.range_coe, ht]
  have : Finite t := by
    have h1 : LinearIndependent F fun x : t => (⟨x, subset_span x.2⟩ : span F t) :=
      LinearIndependent.of_comp (span F t).subtype hli
    exact h1.finite
  have := Fintype.ofFinite t
  have hcard : Fintype.card t = finrank F (span F s) := by
    rw [← hrange, finrank_span_eq_card hli]
  let ε := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => ε.symm j, fun j => hts (ε.symm j).2, hli.comp _ ε.symm.injective, ?_⟩
  have h1 : Set.range (fun j => (ε.symm j : V)) = Set.range ((↑) : t → V) :=
    ε.symm.surjective.range_comp ((↑) : t → V)
  rw [h1, hrange]

/-- A nonzero minor of a bilinear pairing. -/
theorem exists_minor {W : Type*} [AddCommGroup W] [Module F W] (B : V →ₗ[F] W →ₗ[F] F) {n : ℕ}
    {v : Fin n → V} {t : Set W} (hv : ∀ c : Fin n → F, (∀ u ∈ t, B (∑ j, c j • v j) u = 0) → c = 0) :
    ∃ u : Fin n → W, (∀ j, u j ∈ t) ∧ (Matrix.of fun j k => B (v j) (u k)).det ≠ 0 := by
  let ev : W → (Fin n → F) := fun u j => B (v j) u
  have hspan : span F (ev '' t) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, h1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine hφ ?_
    have h2 : ∀ x, φ x = ∑ j, x j * φ (Pi.single j 1) := by
      intro x
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have h3 := hv (fun j => φ (Pi.single j 1)) fun u hu => by
      have h4 : φ (ev u) = 0 := h1 (subset_span ⟨u, hu, rfl⟩)
      rw [h2] at h4
      rw [map_sum, LinearMap.sum_apply, ← h4]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    refine LinearMap.ext fun x => ?_
    rw [h2, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [congrFun h3 j, Pi.zero_apply, mul_zero]
  obtain ⟨b, hb, hli, -⟩ := exists_fin_independent (F := F) (ev '' t)
  have hn : finrank F (span F (ev '' t)) = n := by
    rw [hspan, finrank_top, finrank_fin_fun]
  choose u hu hub using fun k : Fin n => hb (Fin.cast hn.symm k)
  refine ⟨u, hu, ?_⟩
  have hli' : LinearIndependent F fun k => ev (u k) := by
    have h1 : (fun k => ev (u k)) = b ∘ Fin.cast hn.symm := funext hub
    rw [h1]
    exact hli.comp _ (Fin.cast_injective _)
  have h2 : (Matrix.of fun j k => B (v j) (u k)) = (Matrix.of fun k => ev (u k)).transpose := rfl
  rw [h2, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_row_iff_isUnit.1 hli'))

end Minor

section Rank

variable {F : Type*} [Field F] {σ : Type*} {Ψ : Fun σ F} {e a m : ℕ}

/-- The rank of a linear form is given by a minor. -/
theorem exists_minor_of_rank [Finite σ] (hΨ : Ψ ∈ Form σ F e) (ham : a + m = e)
    {A B : Set (MvPolynomial σ F)} {S : Submodule F (MvPolynomial σ F)} (hS : span F A = S)
    {Y : MvPolynomial σ F} (hA : ∀ f ∈ A, Y * f ∈ Pol σ F a) (hB : span F B = Pol σ F m)
    [FiniteDimensional F ((S.map (LinearMap.mulLeft F Y)).map (quo (kerIdeal Ψ)))] :
    ∃ v u : Fin (finrank F ((S.map (LinearMap.mulLeft F Y)).map (quo (kerIdeal Ψ)))) →
        MvPolynomial σ F,
      (∀ j, v j ∈ A) ∧ (∀ j, u j ∈ B) ∧ (Matrix.of fun j k => Ψ (Y * v j * u k)).det ≠ 0 := by
  subst hS
  let θ := (quo (kerIdeal Ψ)).comp (LinearMap.mulLeft F Y)
  have h1 : ((span F A).map (LinearMap.mulLeft F Y)).map (quo (kerIdeal Ψ)) = span F (θ '' A) := by
    rw [← Submodule.map_comp, Submodule.map_span]
  have hfd : FiniteDimensional F (span F (θ '' A)) := by rw [← h1]; infer_instance
  rw [h1]
  obtain ⟨b, hb, hli, -⟩ := exists_fin_independent (F := F) (θ '' A)
  choose v hv hvb using hb
  let Bil : MvPolynomial σ F →ₗ[F] MvPolynomial σ F →ₗ[F] F :=
    (LinearMap.mul F (MvPolynomial σ F)).compr₂ Ψ
  obtain ⟨u, hu, hdet⟩ := exists_minor Bil (v := fun j => Y * v j) (t := B) fun c hc => by
    have h2 : Y * ∑ j, c j • v j ∈ kerIdeal Ψ := by
      have h3 : Y * ∑ j, c j • v j = ∑ j, c j • (Y * v j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
      rw [h3]
      refine mem_kerIdeal_of_pol hΨ ham (sum_mem fun j _ => smul_mem _ _ (hA _ (hv j))) fun u hu => ?_
      rw [← hB] at hu
      refine span_induction (p := fun u _ => Ψ ((∑ j, c j • (Y * v j)) * u) = 0) hc (by simp)
        (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
        (fun s a _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hu
    have h3 : ∑ j, c j • b j = 0 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h2
      rw [← h2]
      change _ = θ (∑ j, c j • v j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hvb]
    exact funext (Fintype.linearIndependent_iff.1 hli c h3)
  exact ⟨v, u, hv, hu, hdet⟩

/-- A nonzero minor bounds the rank from below. -/
theorem le_rank_of_minor {W : Submodule F (MvPolynomial σ F)} {Y : MvPolynomial σ F} {n : ℕ}
    [FiniteDimensional F ((W.map (LinearMap.mulLeft F Y)).map (quo (kerIdeal Ψ)))]
    {v u : Fin n → MvPolynomial σ F} (hv : ∀ j, v j ∈ W)
    (hdet : (Matrix.of fun j k => Ψ (Y * v j * u k)).det ≠ 0) :
    n ≤ finrank F ((W.map (LinearMap.mulLeft F Y)).map (quo (kerIdeal Ψ))) := by
  let w : Fin n → (W.map (LinearMap.mulLeft F Y)).map (quo (kerIdeal Ψ)) := fun j =>
    ⟨quo (kerIdeal Ψ) (Y * v j), ⟨_, ⟨v j, hv j, rfl⟩, rfl⟩⟩
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∑ j, c j • (Y * v j) ∈ kerIdeal Ψ := by
      have h2 := congrArg Subtype.val hc
      rw [Submodule.coe_sum] at h2
      refine Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ h2)
      change quo (kerIdeal Ψ) _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    have h3 := Matrix.linearIndependent_row_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hdet))
    refine congrFun (funext (Fintype.linearIndependent_iff.1 h3 c ?_) : c = 0)
    ext k
    rw [Finset.sum_apply]
    have h4 := mem_kerIdeal.1 h1 (u k)
    rw [Finset.sum_mul, map_sum] at h4
    rw [Pi.zero_apply, ← h4]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, map_smul]
    rfl
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

/-- The kernel and the rank of a multiplication modulo an ideal. -/
theorem finrank_kernel_add_rank {J : Ideal (MvPolynomial σ F)} (W : Submodule F (MvPolynomial σ F))
    [FiniteDimensional F W] (Y : MvPolynomial σ F) (hJ : ∀ f ∈ W, f ∈ J → Y * f ∈ J) :
    finrank F ((W ⊓ (J.restrictScalars F).comap (LinearMap.mulLeft F Y)).map (quo J)) +
      finrank F ((W.map (LinearMap.mulLeft F Y)).map (quo J)) = finrank F (W.map (quo J)) := by
  have h1 := finrank_map_add W ((quo J).comp (LinearMap.mulLeft F Y))
  have h2 := finrank_quo_add J W
  have h3 := finrank_quo_add J (W ⊓ (J.restrictScalars F).comap (LinearMap.mulLeft F Y))
  have h4 : W ⊓ (J.restrictScalars F).comap (LinearMap.mulLeft F Y) ⊓ J.restrictScalars F =
      W ⊓ J.restrictScalars F := by
    ext f
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hJ f h.1 h.2⟩, h.2⟩⟩
  have h5 : W ⊓ LinearMap.ker ((quo J).comp (LinearMap.mulLeft F Y)) =
      W ⊓ (J.restrictScalars F).comap (LinearMap.mulLeft F Y) := by
    ext f
    refine and_congr_right fun _ => ?_
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [h4] at h3
  rw [h5, Submodule.map_comp] at h1
  omega

end Rank

end GorensteinFourSI
