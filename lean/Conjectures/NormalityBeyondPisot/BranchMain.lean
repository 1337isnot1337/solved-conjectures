import Conjectures.NormalityBeyondPisot.BranchLimit

/-!
# The branch lemma: conclusion
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

/-- The kernel `(t, λ, z) ↦ λ`. -/
noncomputable def lawKernel : Kernel (ℝ × Law × ℝ) ℝ :=
  ofLaw.comap (fun q => q.2.1) (measurable_fst.comp measurable_snd)

instance : IsMarkovKernel lawKernel := by unfold lawKernel; infer_instance

/-- The mean of a test over the last variable. -/
noncomputable def meanTest (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) : (ℝ × Law × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun q => ∫ v, g (q, v) ∂(ofLaw q.2.1))
    (continuous_integral_ofLaw g.continuous (by fun_prop)) ‖g‖
    fun q => abs_mean_le fun v => g.norm_coe_le_norm (q, v)

lemma integrable_ofLaw (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (q : ℝ × Law × ℝ) (Λ : Law) {θ : ℝ → ℝ}
    (hθ : Measurable θ) : Integrable (fun v => g (q, θ v)) (ofLaw Λ) :=
  Integrable.of_bound (g.continuous.measurable.comp (measurable_const.prodMk hθ)).aestronglyMeasurable
    ‖g‖ (Eventually.of_forall fun v => g.norm_coe_le_norm (q, θ v))

/-- Averages of a comparison that holds from some time on. -/
lemma avg_le_of_eventually {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {κ : Kernel E Ω}
    [IsMarkovKernel κ] {u : E} {A I D F : ℕ → Ω → ℝ} {s CD CF : ℝ} (hs : 0 ≤ s)
    (hA : ∀ k, Integrable (A k) (κ u)) (hI : ∀ k, Integrable (I k) (κ u))
    (hD : ∀ k, Integrable (D k) (κ u)) (hF : ∀ k, Integrable (F k) (κ u))
    (hA1 : ∀ k ω, A k ω ≤ 1) (hI0 : ∀ k ω, 0 ≤ I k ω) (hDb : ∀ k ω, |D k ω| ≤ CD)
    (hFb : ∀ k ω, |F k ω| ≤ CF) {k₀ : ℕ}
    (h : ∀ k, k₀ ≤ k → ∀ᵐ ω ∂(κ u), A k ω ≤ I k ω + D k ω + F k ω + s) (N : ℕ) (hN : 0 < N) :
    avg κ N u A ≤ avg κ N u I + avg κ N u D + avg κ N u F + s + k₀ * (1 + CD + CF) * (N : ℝ)⁻¹ := by
  obtain ⟨ω₀⟩ := (κ u).nonempty_of_neZero
  have hC0 : 0 ≤ 1 + CD + CF := by
    have h1 := (abs_nonneg _).trans (hDb 0 ω₀); have h2 := (abs_nonneg _).trans (hFb 0 ω₀); linarith
  have hsumi : ∀ k, ∫ ω, (I k ω + D k ω + F k ω + s) ∂(κ u)
      = ∫ ω, I k ω ∂(κ u) + ∫ ω, D k ω ∂(κ u) + ∫ ω, F k ω ∂(κ u) + s := fun k => by
    have i1 : Integrable (fun ω => I k ω + D k ω) (κ u) := (hI k).add (hD k)
    have i2 : Integrable (fun ω => I k ω + D k ω + F k ω) (κ u) := i1.add (hF k)
    rw [integral_add i2 (integrable_const _), integral_add i1 (hF k), integral_add (hI k) (hD k)]
    simp
  have hterm : ∀ k, ∫ ω, A k ω ∂(κ u) ≤ ∫ ω, I k ω ∂(κ u) + ∫ ω, D k ω ∂(κ u) + ∫ ω, F k ω ∂(κ u) + s
      + if k < k₀ then 1 + CD + CF else 0 := fun k => by
    split_ifs with hk
    · have h2 : ∫ ω, A k ω ∂(κ u) ≤ 1 := by
        have := integral_mono (hA k) (integrable_const (1 : ℝ)) fun ω => hA1 k ω
        simpa using this
      have h3 : 0 ≤ ∫ ω, I k ω ∂(κ u) := integral_nonneg (hI0 k)
      have h4 := norm_integral_le_of_norm_le_const (μ := κ u) (f := D k) (Eventually.of_forall (hDb k))
      have h5 := norm_integral_le_of_norm_le_const (μ := κ u) (f := F k) (Eventually.of_forall (hFb k))
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h4 h5
      linarith [(abs_le.1 h4).1, (abs_le.1 h5).1]
    · rw [add_zero, ← hsumi]
      exact integral_mono_ae (hA k) ((((hI k).add (hD k)).add (hF k)).add (integrable_const _))
        (h k (not_lt.1 hk))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h6 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hterm (k + 1)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    at h6
  have h7 : ∑ k ∈ Finset.range N, (if k + 1 < k₀ then 1 + CD + CF else 0) ≤ k₀ * (1 + CD + CF) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    refine (Finset.card_le_card (t := Finset.range k₀) fun k hk => ?_).trans_eq (Finset.card_range _)
    rw [Finset.mem_filter] at hk
    exact Finset.mem_range.2 (by omega)
  have h9 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add le_rfl h7)) (inv_pos.2 hN0).le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, mul_add, mul_add, mul_add,
    inv_mul_cancel_left₀ hN0.ne'] at h9
  rw [avg, avg, avg, avg, mul_comm _ (N : ℝ)⁻¹]
  exact h9

namespace Sampling

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Kernel ℝ Ω} {a b : ℝ}
  {f : ℝ → ℝ} {α β : ℝ} {x c h : Ω → ℝ} {lam : ℕ → Ω → Law}

/-- The spread test as a function of the past and of the next remainder. -/
noncomputable def spreadTest (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (lam : ℕ → Ω → Law) (W : ℕ → Finset ℝ)
    (M : ℕ) (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (k : ℕ) (ω : Ω) (v : ℝ) : ℝ :=
  spread a b f c h x (W k) M k (fun ω z => g ((phase a b c k ω, lam (natDepth a b k) ω, z), v)) ω

variable (H : Sampling 𝓕₀ P κ a b f α β x c h lam)
include H

/-- The pointwise comparison of a test of the observed quadruple with the sum over all branches. -/
lemma pointwise_le {W : ℕ → Finset ℝ} (hW : ∀ k m ω, labels a b f c h x k m ω ⊆ W k) (M : ℕ) {Z T : ℝ}
    (hT : Real.logb b a + 1 ≤ T) (hZ : ∀ k, 1 ≤ k → ∀ ω,
      ∀ w ∈ labels a b f c h x k (natDepth a b k) ω, |intercept a b f c h x k w ω| ≤ Z)
    (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (h1 : ∀ q, g q ≤ 1) (h0 : ∀ q, 0 ≤ g q)
    {η : ℝ} (hη : 0 < η) (g' : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ)
    (hg : ∀ q ∈ box T Z ×ˢ Icc (0 : ℝ) 1, |g q - g' q| < η) (u : ℝ) :
    ∃ r k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ ω, x ω = u → coord c h x ω ∉ tests a →
      g (shear b (deriv f u) (observe a b f c h x lam k ω))
        ≤ {ω | M < (labels a b f c h x k (natDepth a b k) ω).ncard}.indicator (fun _ => (1 : ℝ)) ω
          + dev a (coord c h x) lam (natDepth a b k) r (spreadTest a b f c h x lam W M g' k) ω
          + spread a b f c h x (W k) M k (fun ω z =>
              meanTest g (phase a b c k ω, lam (natDepth a b k) ω, z)) ω
          + (3 * M + 1) * η := by
  classical
  have ha := H.one_lt_a
  have hl := H.ell_pos
  obtain ⟨δ, hδ, hu⟩ := exists_uniform g T (Z + 1) hη
  obtain ⟨r, hr⟩ := ((pow_inv_tendsto ha).eventually (gt_mem_nhds hδ)).exists
  obtain ⟨k₀, hk₀⟩ := H.intercept_close u (lt_min hδ one_pos)
  refine ⟨r, max k₀ 1, le_max_right _ _, fun k hk ω hω hy => ?_⟩
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  set t := phase a b c k ω with ht
  set Λ := lam (natDepth a b k) ω with hΛ
  set Y := (greedy a)^[natDepth a b k] (coord c h x ω) with hY
  have hyI := H.mem_y ω
  have hYI : Y ∈ Icc (0 : ℝ) 1 := iterate_greedy_mem a ⟨hyI.1, hyI.2.le⟩ _
  have htr : ∀ v ∈ Icc (0 : ℝ) 1, trunc a r v ∈ Icc (0 : ℝ) 1 ∧ |v - trunc a r v| < δ := fun v hv => by
    have h2 := trunc_mem ha r hv
    exact ⟨⟨trunc_nonneg ha r v, h2.1.trans hv.2⟩, by rw [abs_lt]; constructor <;> linarith⟩
  have htT : t ∈ Icc (-T) T := by
    have := H.phase_mem k ω
    exact ⟨by linarith [this.1], this.2.trans hT⟩
  have hzZ : ∀ w ∈ labels a b f c h x k (natDepth a b k) ω, intercept a b f c h x k w ω ∈ Icc (-Z) Z :=
    fun w hw => abs_le.1 (hZ k hk1 ω w hw)
  -- the second comparison
  have hsecond : spreadTest a b f c h x lam W M g' k ω (trunc a r Y)
      ≤ dev a (coord c h x) lam (natDepth a b k) r (spreadTest a b f c h x lam W M g' k) ω
        + spread a b f c h x (W k) M k (fun ω z =>
              meanTest g (phase a b c k ω, lam (natDepth a b k) ω, z)) ω + M * (2 * η) := by
    have e1 : ∫ v, spreadTest a b f c h x lam W M g' k ω (trunc a r v) ∂(ofLaw Λ)
        = spread a b f c h x (W k) M k (fun ω z => ∫ v, g' ((phase a b c k ω, lam (natDepth a b k) ω, z),
            trunc a r v) ∂(ofLaw Λ)) ω :=
      integral_spread (W k) M k (fun v ω z => g' ((phase a b c k ω, lam (natDepth a b k) ω, z),
            trunc a r v)) ω (ofLaw Λ) fun z => integrable_ofLaw g' _ Λ (measurable_trunc r)
    have e2 := H.spread_mono (hW k) M (F := fun ω z => ∫ v, g' ((phase a b c k ω,
        lam (natDepth a b k) ω, z), trunc a r v) ∂(ofLaw Λ)) (F' := fun ω z =>
        meanTest g (phase a b c k ω, lam (natDepth a b k) ω, z)) (η := 2 * η) (by positivity) ω
      fun w hw => by
        change ∫ v, g' ((t, Λ, intercept a b f c h x k w ω), trunc a r v) ∂(ofLaw Λ)
          ≤ ∫ v, g ((t, Λ, intercept a b f c h x k w ω), v) ∂(ofLaw Λ) + 2 * η
        have h3 : ∫ v, g' ((t, Λ, intercept a b f c h x k w ω), trunc a r v) ∂(ofLaw Λ)
            ≤ ∫ v, (g ((t, Λ, intercept a b f c h x k w ω), v) + 2 * η) ∂(ofLaw Λ) := by
          refine integral_mono_ae (integrable_ofLaw g' _ Λ (measurable_trunc r))
            ((integrable_ofLaw g _ Λ measurable_id).add (integrable_const _)) ?_
          filter_upwards [ofLaw_ae Λ] with v hv
          have hz := hzZ w hw
          have h4 := hg ((t, Λ, intercept a b f c h x k w ω), trunc a r v)
            ⟨⟨htT, mem_univ _, hz⟩, (htr v hv).1⟩
          have hz' : intercept a b f c h x k w ω ∈ Icc (-(Z + 1)) (Z + 1) :=
            ⟨by linarith [hz.1], by linarith [hz.2]⟩
          have h5 := hu t htT Λ _ hz' _ hz' v hv _ (htr v hv).1 (by simpa using hδ) (htr v hv).2
          linarith [(abs_lt.1 h4).1, (abs_lt.1 h5).1]
        have i1 : Integrable (fun v => g ((t, Λ, intercept a b f c h x k w ω), v)) (ofLaw Λ) :=
          integrable_ofLaw g _ Λ measurable_id
        rw [integral_add i1 (integrable_const _)] at h3
        simpa using h3
    rw [dev, e1]
    linarith
  -- the first comparison
  have hfirst : (labels a b f c h x k (natDepth a b k) ω).ncard ≤ M →
      g (shear b (deriv f u) (observe a b f c h x lam k ω))
        ≤ spreadTest a b f c h x lam W M g' k ω (trunc a r Y) + (M + 1) * η := by
    intro hM
    have hw := H.sampled_label k (natDepth a b k) ω hy
    rw [hω] at hw
    set w₀ := br b k (f u) with hw₀
    have hnn : ∀ w ∈ labels a b f c h x k (natDepth a b k) ω,
        g ((t, Λ, intercept a b f c h x k w ω), trunc a r Y)
          ≤ g' ((t, Λ, intercept a b f c h x k w ω), trunc a r Y) + η := fun w hw => by
      have := hg ((t, Λ, intercept a b f c h x k w ω), trunc a r Y)
        ⟨⟨htT, mem_univ _, hzZ w hw⟩, (htr Y hYI).1⟩
      linarith [(abs_lt.1 this).2]
    have e1 := H.spread_mono (hW k) M (F := fun ω z => g' ((phase a b c k ω,
        lam (natDepth a b k) ω, z), trunc a r Y) + η) (F' := fun ω z => g' ((phase a b c k ω,
        lam (natDepth a b k) ω, z), trunc a r Y)) hη.le ω fun w _ => le_rfl
    have e2 : g' ((t, Λ, intercept a b f c h x k w₀ ω), trunc a r Y) + η
        ≤ spread a b f c h x (W k) M k (fun ω z => g' ((phase a b c k ω,
        lam (natDepth a b k) ω, z), trunc a r Y) + η) ω := by
      have h6 := Finset.single_le_sum (s := W k) (a := w₀) (f := fun w =>
        if w ∈ labels a b f c h x k (natDepth a b k) ω ∧
          (labels a b f c h x k (natDepth a b k) ω).ncard ≤ M then
          g' ((t, Λ, intercept a b f c h x k w ω), trunc a r Y) + η else 0) (fun w _ => by
            split_ifs with h7
            · exact (h0 _).trans (hnn w h7.1)
            · exact le_rfl) (hW k _ ω hw)
      simp only [hw, hM, and_self, ite_true] at h6
      refine h6.trans (le_of_eq ?_)
      rw [spread]
      exact Finset.sum_congr rfl fun w _ => if_congr (by simp [hM]) rfl rfl
    have hcl := hk₀ k ((le_max_left _ _).trans hk) ω hω
    set Zt := (shear b (deriv f u) (observe a b f c h x lam k ω)).1.2.2 with hZt
    have hz := hzZ w₀ hw
    have hcl1 := abs_lt.1 (hcl.trans_le (min_le_right _ _))
    have h8 := hu t htT Λ Zt ⟨by linarith [hz.1, hcl1.1], by linarith [hz.2, hcl1.2]⟩
      (intercept a b f c h x k w₀ ω) ⟨by linarith [hz.1], by linarith [hz.2]⟩ Y hYI _ (htr Y hYI).1
      (hcl.trans_le (min_le_left _ _)) (htr Y hYI).2
    have h9 := hnn w₀ hw
    have e3 : g (shear b (deriv f u) (observe a b f c h x lam k ω)) = g ((t, Λ, Zt), Y) := rfl
    rw [e3]
    have h10 := (abs_lt.1 h8).2
    change _ ≤ spread a b f c h x (W k) M k (fun ω z => g' ((phase a b c k ω,
        lam (natDepth a b k) ω, z), trunc a r Y)) ω + _
    linarith
  by_cases hM : (labels a b f c h x k (natDepth a b k) ω).ncard ≤ M
  · rw [indicator_of_notMem (by simpa using hM)]
    linarith [hfirst hM]
  · have hs0 : ∀ G : Ω → ℝ → ℝ, spread a b f c h x (W k) M k G ω = 0 := fun G => by simp [spread, hM]
    have h11 : spreadTest a b f c h x lam W M g' k ω (trunc a r Y) = 0 := hs0 _
    rw [h11, hs0] at hsecond
    rw [indicator_of_mem (by simpa using hM), hs0]
    have := h1 (shear b (deriv f u) (observe a b f c h x lam k ω))
    have h12 : 0 ≤ M * η := by positivity
    linarith


lemma measurable_spreadTest (W : ℕ → Finset ℝ) (M : ℕ) (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (k : ℕ) :
    Measurable fun q : Past (past 𝓕₀ a (coord c h x) (natDepth a b k)) × ℝ =>
      spreadTest a b f c h x lam W M g k q.1 q.2 := H.measurable_spread (W k) M g

lemma abs_spreadTest_le {W : ℕ → Finset ℝ} (hW : ∀ k m ω, labels a b f c h x k m ω ⊆ W k) (M : ℕ)
    (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (k : ℕ) (ω : Ω) (v : ℝ) :
    |spreadTest a b f c h x lam W M g k ω v| ≤ M * ‖g‖ :=
  H.abs_spread_le (hW k) M (norm_nonneg _) (fun _ _ => g.norm_coe_le_norm _) ω

lemma integrable_observed (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (s : ℝ) (ν : Measure Ω) [IsFiniteMeasure ν]
    (k : ℕ) : Integrable (fun ω => g (shear b s (observe a b f c h x lam k ω))) ν :=
  Integrable.of_bound (g.continuous.measurable.comp ((continuous_shear
    (by linarith [H.one_lt_b]) s).measurable.comp (H.measurable_observe k))).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun _ => g.norm_coe_le_norm _)

lemma measurableSet_many (M k : ℕ) :
    MeasurableSet {ω | M < (labels a b f c h x k (natDepth a b k) ω).ncard} := by
  have := measurableSet_lt (measurable_const (a := (M : ℝ))) ((H.measurable_ncard k (natDepth a b k)).mono
    (past_le (a := a) H.le H.measurable_y _) le_rfl)
  simpa only [Nat.cast_lt] using this

lemma integrable_many (M : ℕ) (ν : Measure Ω) [IsFiniteMeasure ν] (k : ℕ) :
    Integrable ({ω | M < (labels a b f c h x k (natDepth a b k) ω).ncard}.indicator
      fun _ => (1 : ℝ)) ν := (integrable_const _).indicator (H.measurableSet_many M k)

lemma integrable_spread_dev {W : ℕ → Finset ℝ} (hW : ∀ k m ω, labels a b f c h x k m ω ⊆ W k) (M : ℕ)
    (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (r : ℕ) (ν : Measure Ω) [IsFiniteMeasure ν] (k : ℕ) :
    Integrable (dev a (coord c h x) lam (natDepth a b k) r (spreadTest a b f c h x lam W M g k)) ν :=
  Integrable.of_bound ((measurable_dev H.law _ _ (H.measurable_spreadTest W M g k)).mono
    (past_le (a := a) H.le H.measurable_y _) le_rfl).aestronglyMeasurable (2 * (M * ‖g‖))
    (Eventually.of_forall (abs_dev_le (fun ω v => H.abs_spreadTest_le hW M g k ω v)))

lemma measurable_spread_mean (W : ℕ → Finset ℝ) (M : ℕ) (G : (ℝ × Law × ℝ) →ᵇ ℝ) (k : ℕ) :
    Measurable (spread a b f c h x (W k) M k (fun ω z =>
      G (phase a b c k ω, lam (natDepth a b k) ω, z))) := by
  classical
  refine Finset.measurable_sum _ fun w _ => Measurable.ite (H.measurableSet_few M k w) ?_
    measurable_const
  exact G.continuous.measurable.comp (H.measurable_site k w)

lemma integrable_spread_mean {W : ℕ → Finset ℝ} (hW : ∀ k m ω, labels a b f c h x k m ω ⊆ W k) (M : ℕ)
    (G : (ℝ × Law × ℝ) →ᵇ ℝ) (ν : Measure Ω) [IsFiniteMeasure ν] (k : ℕ) :
    Integrable (spread a b f c h x (W k) M k (fun ω z =>
      G (phase a b c k ω, lam (natDepth a b k) ω, z))) ν :=
  Integrable.of_bound (H.measurable_spread_mean W M G k).aestronglyMeasurable
    (M * ‖G‖) (Eventually.of_forall fun ω => H.abs_spread_le (hW k) M (norm_nonneg _)
      (fun _ _ => G.norm_coe_le_norm _) ω)

/-- The averaged comparison. -/
lemma average_le {W : ℕ → Finset ℝ} (hW : ∀ k m ω, labels a b f c h x k m ω ⊆ W k) (M : ℕ) {Z T : ℝ}
    (hT : Real.logb b a + 1 ≤ T) (hZ : ∀ k, 1 ≤ k → ∀ ω,
      ∀ w ∈ labels a b f c h x k (natDepth a b k) ω, |intercept a b f c h x k w ω| ≤ Z)
    [IsMarkovKernel κ]
    (g : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ) (h1 : ∀ q, g q ≤ 1) (h0 : ∀ q, 0 ≤ g q)
    {η : ℝ} (hη : 0 < η) (g' : ((ℝ × Law × ℝ) × ℝ) →ᵇ ℝ)
    (hg : ∀ q ∈ box T Z ×ˢ Icc (0 : ℝ) 1, |g q - g' q| < η) (u : ℝ)
    (hu1 : ∀ᵐ ω ∂(κ u), x ω = u) (hu2 : ∀ᵐ ω ∂(κ u), coord c h x ω ∉ tests a) :
    ∃ r : ℕ, ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      avg κ N u (fun k ω => g (shear b (deriv f u) (observe a b f c h x lam k ω)))
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            (κ u).real {ω | M < (labels a b f c h x (k + 1) (natDepth a b (k + 1)) ω).ncard}
          + avg κ N u (fun k => dev a (coord c h x) lam (natDepth a b k) r
              (spreadTest a b f c h x lam W M g' k))
          + ∫ q, meanTest g q ∂(intercepts a b f c h x lam W M (κ u) N)
          + (3 * M + 1) * η + C * (N : ℝ)⁻¹ := by
  obtain ⟨r, k₀, hk₀, hpt⟩ := H.pointwise_le hW M hT hZ g h1 h0 hη g' hg u
  have h2 := avg_le_of_eventually (κ := κ) (u := u) (s := (3 * M + 1) * η) (by positivity)
    (H.integrable_observed g (deriv f u) (κ u)) (H.integrable_many M (κ u))
    (H.integrable_spread_dev hW M g' r (κ u)) (H.integrable_spread_mean hW M (meanTest g) (κ u))
    (fun k ω => h1 _) (fun k ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    (fun k ω => abs_dev_le (fun ω v => H.abs_spreadTest_le hW M g' k ω v) ω)
    (fun k ω => H.abs_spread_le (hW k) M (norm_nonneg _)
      (fun _ _ => (meanTest g).norm_coe_le_norm _) ω)
    (k₀ := k₀) fun k hk => by
      filter_upwards [hu1, hu2] with ω e1 e2 using hpt k hk ω e1 e2
  refine ⟨r, k₀ * (1 + 2 * (M * ‖g'‖) + M * ‖meanTest g‖), fun N hN => ?_⟩
  rw [H.integral_intercepts M u N (meanTest g)]
  refine (h2 N hN).trans_eq ?_
  congr 4
  rw [avg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator (H.measurableSet_many M (k + 1)), setIntegral_const]
  simp

/-- **Branch lemma.** For almost every sampled value `u` of `x`, every weak limit `Q` of the time
averages of the conditional laws of `(t_k, λ_j, X_k, Y_j)` given `x = u` has the property that the
joint law of `(t, λ, Z)` and `Y`, with `Z = X - f'(u) b ^ t Y`, is absolutely continuous with respect
to the measure under which `Y` has conditional law `λ` given `(t, λ, Z)`. -/
theorem branch_lemma [IsProbabilityMeasure P] [IsMarkovKernel κ] : ∀ᵐ u ∂(P.map x),
    ∀ l : Filter ℕ, l.NeBot → l ≤ atTop → ∀ Q : Measure (ℝ × Law × ℝ × ℝ), IsProbabilityMeasure Q →
      IsTimeLimit κ u (observe a b f c h x lam) l Q →
      Q.map (shear b (deriv f u)) ≪ (Q.map fun q => (shear b (deriv f u) q).1) ⊗ₘ lawKernel := by
  have hb0 : 0 < b := by linarith [H.one_lt_b]
  choose W hW using H.exists_labels_subset
  obtain ⟨Z, hZ0, hZ⟩ := H.exists_intercept_bound
  set T := Real.logb b a + 1 with hT
  obtain ⟨G, hG⟩ := exists_countable_tests ((isCompact_box T Z).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  have hdev : ∀ᵐ u ∂(P.map x), ∀ M n r : ℕ, Tendsto (fun N => avg κ N u (fun k =>
      dev a (coord c h x) lam (natDepth a b k) r (spreadTest a b f c h x lam W M (G n) k)))
        atTop (𝓝 0) := by
    rw [ae_all_iff]; intro M'
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro r
    exact ae_tendsto_avg_dev (r := fun _ => r) H.le H.measurable_y H.law H.isMarkov
      (fun k l hkl => natDepth_add H.one_lt_a H.one_lt_b r hkl)
      (fun k => H.measurable_spreadTest W M' (G n) k)
      (fun k ω v => H.abs_spreadTest_le hW M' (G n) k ω v)
  have hx1 : ∀ᵐ u ∂(P.map x), ∀ᵐ ω ∂(κ u), x ω = u := by
    refine Measure.ae_ae_of_ae_compProd (p := fun q : ℝ × Ω => x q.2 = q.1) ?_
    rw [H.disint]
    refine (ae_map_iff (H.measurable_x.prodMk measurable_id).aemeasurable ?_).2
      (Eventually.of_forall fun ω => rfl)
    exact measurableSet_eq_fun (H.measurable_x.comp measurable_snd) measurable_fst
  have hx2 : ∀ᵐ u ∂(P.map x), ∀ᵐ ω ∂(κ u), coord c h x ω ∉ tests a := by
    refine Measure.ae_ae_of_ae_comp (p := fun ω => coord c h x ω ∉ tests a) ?_
    rw [H.isMarkov]
    have h1 := H.atomless_y
    have h2 : ∀ᵐ y ∂(P.map (coord c h x)), y ∉ tests a := (countable_tests a).ae_notMem _
    exact ae_of_ae_map H.measurable_y.aemeasurable h2
  filter_upwards [H.tight_natural, hdev, hx1, hx2] with u htight hdev hu1 hu2 l hl hle Q hQ hlim
  set s := deriv f u with hs
  have hsm := (continuous_shear hb0 s).measurable
  have hQs : IsProbabilityMeasure (Q.map (shear b s)) :=
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have efst : (Q.map (shear b s)).map Prod.fst = Q.map fun q => (shear b s q).1 :=
    Measure.map_map measurable_fst hsm
  rw [← efst]
  refine ac_compProd_of_le fun ε hε => ?_
  obtain ⟨M, hM⟩ := htight ε hε
  -- a limit of the intercept measures along an ultrafilter
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of l with h𝒰
  have h𝒰l : (𝒰 : Filter ℕ) ≤ l := Ultrafilter.of_le l
  have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := h𝒰l.trans hle
  set R : ℕ → FiniteMeasure (ℝ × Law × ℝ) := fun i =>
    ⟨intercepts a b f c h x lam W M (κ u) i, inferInstance⟩ with hR
  have hK := isCompact_setOfPred_finiteMeasure_le_of_isCompact (M : ℝ≥0) (isCompact_box T Z)
  have hRK : ∀ i, R i ∈ {μ : FiniteMeasure (ℝ × Law × ℝ) | μ.mass ≤ (M : ℝ≥0) ∧ μ (box T Z)ᶜ = 0} := by
    intro i
    constructor
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      exact_mod_cast H.intercepts_mass_le hW M u i
    · rw [FiniteMeasure.null_iff_toMeasure_null]
      exact H.intercepts_box le_rfl hZ W M (κ u) i
  obtain ⟨R₀, -, hR₀⟩ := hK.ultrafilter_le_nhds' (𝒰.map R)
    (Filter.mem_map.2 (Filter.univ_mem' hRK))
  have hR₀' : Tendsto R 𝒰 (𝓝 R₀) := hR₀
  refine ⟨R₀, inferInstance, fun g hg0 hg1 => ?_⟩
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set η := θ / (3 * M + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n, hn⟩ := hG g η hη0
  obtain ⟨r, C, hC⟩ := H.average_le hW M le_rfl hZ g hg1 hg0 hη0 (G n) hn u hu1 hu2
  have t1 : Tendsto (fun i => avg κ i u fun k ω => g (shear b s (observe a b f c h x lam k ω))) 𝒰
      (𝓝 (∫ q, g q ∂(Q.map (shear b s)))) := by
    rw [integral_map hsm.aemeasurable g.continuous.aestronglyMeasurable]
    exact (hlim (g.compContinuous ⟨shear b s, continuous_shear hb0 s⟩)).mono_left h𝒰l
  have t2 := (hdev M n r).mono_left h𝒰le
  have t3 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hR₀') (meanTest g)
  have t4 : Tendsto (fun i : ℕ => C * (i : ℝ)⁻¹) 𝒰 (𝓝 (C * 0)) :=
    ((tendsto_natCast_atTop_atTop.inv_tendsto_atTop).const_mul C).mono_left h𝒰le
  have t5 := (((t2.const_add ε).add t3).add_const θ).add t4
  have hfin := le_of_tendsto_of_tendsto t1 t5 (by
    filter_upwards [h𝒰le hM, h𝒰le (eventually_gt_atTop 0)] with i h1 h2
    have h3 := hC i h2
    have h4 : (3 * (M : ℝ) + 1) * η = θ := by rw [hη]; field_simp
    rw [h4] at h3
    refine h3.trans ?_
    change _ ≤ ε + _ + ∫ q, meanTest g q ∂(intercepts a b f c h x lam W M (κ u) i) + θ + _
    linarith)
  have e1 : ∫ q, g q ∂((R₀ : Measure (ℝ × Law × ℝ)) ⊗ₘ lawKernel) = ∫ q, meanTest g q ∂(R₀ : Measure _) := by
    rw [Measure.integral_compProd (g.integrable _)]
    rfl
  rw [e1]
  linarith

omit H mΩ in
/-- Under the conclusion of the branch lemma, atomless conditional laws give atomless marginals. -/
theorem atomless_of_ac (hb : 0 < b) {s : ℝ} (hs : s ≠ 0) {Q : Measure (ℝ × Law × ℝ × ℝ)}
    [IsProbabilityMeasure Q]
    (hac : Q.map (shear b s) ≪ (Q.map fun q => (shear b s q).1) ⊗ₘ lawKernel)
    (hlam : ∀ᵐ q ∂Q, NullSingletonClass (ofLaw q.2.1)) :
    NullSingletonClass (Q.map fun q => q.2.2.1) ∧ NullSingletonClass (Q.map fun q => q.2.2.2) := by
  have hsm := (continuous_shear hb s).measurable
  have hsm1 : Measurable fun q => (shear b s q).1 := measurable_fst.comp hsm
  -- graphs are null
  have key : ∀ γ : ℝ × Law × ℝ → ℝ, Measurable γ → Q {q | (shear b s q).2 = γ (shear b s q).1} = 0 := by
    intro γ hγ
    have hS : MeasurableSet {q : (ℝ × Law × ℝ) × ℝ | q.2 = γ q.1} :=
      measurableSet_eq_fun measurable_snd (hγ.comp measurable_fst)
    have h1 : (Q.map (shear b s)) {q | q.2 = γ q.1} = 0 := by
      refine hac ?_
      rw [Measure.compProd_apply hS, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hsm1]
      refine (lintegral_eq_zero_iff ((Kernel.measurable_kernel_prodMk_left hS).comp hsm1)).2 ?_
      filter_upwards [hlam] with q hq
      have e : Prod.mk (shear b s q).1 ⁻¹' {q | q.2 = γ q.1} = {γ (shear b s q).1} := by
        ext v; simp
      rw [Function.comp_apply, e]
      exact measure_singleton (μ := ofLaw q.2.1) _
    rwa [Measure.map_apply hsm hS] at h1
  constructor
  · refine ⟨fun v => ?_⟩
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton v)]
    refine measure_mono_null ?_ (key (fun q => (v - q.2.2) / (s * b ^ q.1)) ?_)
    · intro q hq
      have h1 : q.2.2.1 = v := hq
      have h2 : 0 < b ^ q.1 := Real.rpow_pos_of_pos hb _
      simp only [mem_ofPred_eq, shear]
      rw [h1]; field_simp; ring
    · have : Measurable fun q : ℝ × Law × ℝ => b ^ q.1 :=
        (Real.continuous_const_rpow hb.ne').measurable.comp measurable_fst
      fun_prop
  · refine ⟨fun v => ?_⟩
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton v)]
    refine measure_mono_null (fun q hq => ?_) (key (fun _ => v) measurable_const)
    exact hq

end Sampling

end NormalityBeyondPisot
