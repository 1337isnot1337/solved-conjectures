import Conjectures.BerndtssonZeros.Block
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear coordinates adapted to a cone without lines
-/

open Set Filter Topology

namespace BerndtssonZeros

variable {n : ℕ} {K K' : Set (Fin n → ℝ)}

/-- Coordinates that are positive on `K` and equal to `1` at a point of `K'`. -/
theorem exists_geo_of (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (hK : IsOpenConvexCone K)
    (hK' : WellInside K' K) (pos : ∀ x ∈ K, ∀ i, 0 < A x i) {e : Fin n → ℝ} (he : e ∈ K')
    (he' : e ∈ K) (hAe : ∀ i, A e i = 1) : ∃ r C, Geo K K' A r C := by
  have cA : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have cB : Continuous A.symm := A.symm.toLinearMap.continuous_of_finiteDimensional
  have hO : IsOpen (A.symm ⁻¹' (K' ∩ K)) := (hK'.isOpen.inter hK.isOpen).preimage cB
  have h1 : A e ∈ A.symm ⁻¹' (K' ∩ K) := by
    rw [mem_preimage, A.symm_apply_apply]; exact ⟨he, he'⟩
  obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.1 hO _ h1
  obtain ⟨a, ha0, ha⟩ : ∃ a, 0 ≤ a ∧ ∀ x, ‖A x‖ ≤ a * ‖x‖ :=
    ⟨_, norm_nonneg _, (⟨A.toLinearMap, cA⟩ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).le_opNorm⟩
  obtain ⟨b, hb0, hb'⟩ : ∃ b, 0 ≤ b ∧ ∀ x, ‖A.symm x‖ ≤ b * ‖x‖ :=
    ⟨_, norm_nonneg _, (⟨A.symm.toLinearMap, cB⟩ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).le_opNorm⟩
  have hn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have gen : ∀ x y : Fin n → ℝ, ∀ c, 0 ≤ c → ‖y‖ ≤ c * ‖x‖ → euc y ≤ √n * c * euc x := by
    intro x y c hc h
    calc euc y ≤ √n * ‖y‖ := euc_le y
      _ ≤ √n * (c * euc x) := by gcongr; exact h.trans (by gcongr; exact norm_le_euc x)
      _ = _ := by ring
  refine ⟨min (r₀ / 2) (1 / 2), 1 + √n * a + √n * b, pos, by positivity, min_le_right _ _,
    fun x s hs hx => ?_, ?_, fun x => ?_, fun x => ?_⟩
  · have h2 : A (s⁻¹ • x) ∈ Metric.ball (A e) r₀ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr₀]
      intro i
      rw [hAe, map_smul, Pi.smul_apply, smul_eq_mul, Real.dist_eq]
      have e1 : s⁻¹ * A x i - 1 = s⁻¹ * (A x i - s) := by field_simp
      rw [e1, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs]
      have h3 := hx i
      have h4 : min (r₀ / 2) (1 / 2) * s ≤ r₀ / 2 * s := by gcongr; exact min_le_left _ _
      nlinarith
    have h3 := hb h2
    rw [mem_preimage, A.symm_apply_apply] at h3
    have h4 := hK'.smul_mem s hs _ h3.1; have h5 := hK.smul_mem s hs _ h3.2
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at h4 h5
    exact ⟨h4, h5⟩
  · have : 0 ≤ √(n:ℝ) * a := by positivity
    have : 0 ≤ √(n:ℝ) * b := by positivity
    linarith
  · refine (gen x _ a ha0 (ha x)).trans (mul_le_mul_of_nonneg_right ?_ (euc_nonneg _))
    have : 0 ≤ √(n:ℝ) * b := by positivity
    linarith
  · have h := gen (A x) x b hb0 (by simpa using hb' (A x))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (euc_nonneg _))
    have : 0 ≤ √(n:ℝ) * a := by positivity
    linarith

/-- A nonzero functional that is nonnegative on an open set is positive there. -/
lemma pos_of_nonneg (hK : IsOpen K) {f : Module.Dual ℝ (Fin n → ℝ)} (hf : f ≠ 0)
    (h : ∀ x ∈ K, 0 ≤ f x) : ∀ x ∈ K, 0 < f x := by
  intro x hx
  refine (h x hx).lt_of_ne' fun h0 => hf ?_
  refine LinearMap.ext fun v => ?_
  have t : Tendsto (fun s : ℝ => x - s • v) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun s : ℝ => x - s • v := by fun_prop
    have := this.tendsto 0
    simp only [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t' : Tendsto (fun s : ℝ => x + s • v) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun s : ℝ => x + s • v := by fun_prop
    have := this.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (((t.eventually (hK.mem_nhds hx)).and
    (t'.eventually (hK.mem_nhds hx))).and self_mem_nhdsWithin).exists
  have hs : 0 < s := h3
  have a1 := h _ h1; have a2 := h _ h2
  rw [map_sub, map_smul, h0, smul_eq_mul] at a1
  rw [map_add, map_smul, h0, smul_eq_mul] at a2
  change f v = 0
  nlinarith

/-- **Adapted coordinates exist.** -/
theorem exists_geo (hn : 0 < n) (hK : IsOpenConvexCone K) (hL : ContainsNoLine (closure K))
    (hK' : WellInside K' K) : ∃ A r C, Geo K K' A r C := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨e, he0, he⟩ : ∃ e, e ≠ 0 ∧ e ∈ K' := by
    obtain ⟨e, h1, h2⟩ := (dense_compl_singleton (0 : Fin n → ℝ)).inter_open_nonempty K' hK'.isOpen
      hK'.nonempty
    exact ⟨e, h2, h1⟩
  have heK : e ∈ K := hK'.closure_subset ⟨subset_closure he, he0⟩
  set D : Set (Module.Dual ℝ (Fin n → ℝ)) := {f | ∀ x ∈ K, 0 ≤ f x} with hD
  have h0c : (0 : Fin n → ℝ) ∈ closure K := by
    have t : Tendsto (fun s : ℝ => s • e) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => s • e := by fun_prop
      have := this.tendsto 0
      simp only [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto t (eventually_mem_nhdsWithin.mono fun s hs => hK.smul_mem s hs e heK)
  have hspan : ⊤ ≤ Submodule.span ℝ D := by
    have hco : (Submodule.span ℝ D).dualCoannihilator = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      by_contra hv0
      obtain ⟨s, hs⟩ := hL 0 v hv0
      rw [zero_add] at hs
      obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_point_closed hK.convex.closure
        isClosed_closure hs
      have hc : c < 0 := by simpa using h2 0 h0c
      have hf : (f : Module.Dual ℝ (Fin n → ℝ)) ∈ D := fun x hx => by
        by_contra! hneg
        have hneg' : f x < 0 := hneg
        have := h2 _ (subset_closure (hK.smul_mem (c / f x) (div_pos_of_neg_of_neg hc hneg') x hx))
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg'.ne] at this
        exact lt_irrefl _ this
      have h3 : f v = 0 := hv _ (Submodule.subset_span hf)
      rw [map_smul, h3, smul_zero] at h1
      linarith
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ D), hco]
    simp
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin n) ℝ (Module.Dual ℝ (Fin n → ℝ)), ∀ i, b i ∈ D := by
    have : Finite _ := Module.Finite.finite_basis (Module.Basis.ofSpan hspan)
    have := Fintype.ofFinite ((linearIndepOn_empty ℝ id).extend (empty_subset D))
    have hc := Module.finrank_eq_card_basis (Module.Basis.ofSpan hspan)
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hc
    refine ⟨(Module.Basis.ofSpan hspan).reindex (Fintype.equivOfCardEq (by simpa using hc.symm)),
      fun i => ?_⟩
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hspan ⟨_, rfl⟩
  have hpos : ∀ i, ∀ x ∈ K, 0 < b i x := fun i => pos_of_nonneg hK.isOpen (b.ne_zero i) (hb i)
  let A₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (b i e)⁻¹ • b i
  have inj : Function.Injective A₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro f
    have h1 : ∀ i, b i x = 0 := fun i => by
      have h2 : (b i e)⁻¹ * b i x = 0 := congrFun hx i
      exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (hpos i e heK).ne')
    rw [← b.sum_repr f, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply, h1, smul_zero]
  have hA : ∀ x i, LinearEquiv.ofInjectiveEndo A₀ inj x i = (b i e)⁻¹ * b i x := fun _ _ => rfl
  obtain ⟨r, C, h⟩ := exists_geo_of (LinearEquiv.ofInjectiveEndo A₀ inj) hK hK'
    (fun x hx i => by rw [hA]; exact mul_pos (inv_pos.2 (hpos i e heK)) (hpos i x hx)) he heK
    (fun i => by rw [hA]; exact inv_mul_cancel₀ (hpos i e heK).ne')
  exact ⟨_, r, C, h⟩

end BerndtssonZeros
