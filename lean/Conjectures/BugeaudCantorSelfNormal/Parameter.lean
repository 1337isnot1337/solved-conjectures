import Conjectures.BugeaudCantorSelfNormal.Localize
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Measure.Regular

/-!
# The parameter theorem

Almost every parameter for a self-similar probability gives an equidistributed orbit, when the base
varies with the parameter and when the base is fixed.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {m : ℕ}

lemma continuous_code {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u : Fin m → ℝ) :
    Continuous (code r u) := by
  refine continuous_tsum (u := fun i => r ^ i * ∑ j, |u j|) (fun i => by fun_prop)
    ((summable_geometric_of_lt_one hr0.le hr1).mul_right _) fun i ω => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 i)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |u j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ _)) (by positivity)

/-- An almost sure property of the coded point holds for almost every parameter. -/
lemma ae_ssLaw {p : Fin m → ℝ} (hp : Weights p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u : Fin m → ℝ) {Q : ℝ → Prop} (h : ∀ᵐ ω ∂(codeLaw p), Q (code r u ω)) :
    ∀ᵐ t ∂(ssLaw p r u), Q t := by
  have hP := hp.isProbabilityMeasure_code
  have hP' := isProbabilityMeasure_ssLaw hp r u
  obtain ⟨G₀, hG₀, h1⟩ := eventually_iff_exists_mem.1 h
  obtain ⟨G₁, h2, h3, h4⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 hG₀)
  have hG : ∀ ω ∈ G₁ᶜ, Q (code r u ω) := fun ω hω => h1 ω (not_not.1 fun h5 => hω (h2 h5))
  have hG0 : codeLaw p G₁ᶜ = 1 := (prob_compl_eq_one_iff h3).2 h4
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨K, hK, hKc, hK1⟩ := h3.compl.exists_isCompact_lt_add (measure_ne_top (codeLaw p) _)
    (ε := ε) (by exact_mod_cast hε.ne')
  have hKi : IsCompact (code r u '' K) := hKc.image (continuous_code hr0 hr1 u)
  have h1 : {t | ¬Q t} ⊆ (code r u '' K)ᶜ := by
    rintro _ ht ⟨ω, hω, rfl⟩; exact ht (hG ω (hK hω))
  have h2 : codeLaw p K ≤ ssLaw p r u (code r u '' K) := by
    rw [ssLaw_apply _ _ _ hKi.measurableSet]
    exact measure_mono fun ω hω => mem_image_of_mem _ hω
  rw [hG0] at hK1
  rw [zero_add]
  refine (measure_mono h1).trans ?_
  rw [prob_compl_eq_one_sub hKi.measurableSet, tsub_le_iff_left]
  exact hK1.le.trans (by gcongr)

/-- A nonvanishing continuous function on an interval has a constant sign. -/
lemma exists_sign {I : Set ℝ} (hI : I.OrdConnected) {g : ℝ → ℝ} (hg : ContinuousOn g I)
    (h0 : ∀ t ∈ I, g t ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ I, 0 < σ * g t := by
  by_cases h : ∀ t ∈ I, 0 < g t
  · exact ⟨1, Or.inl rfl, fun t ht => by simpa using h t ht⟩
  · push Not at h
    obtain ⟨s, hs, hs0⟩ := h
    refine ⟨-1, Or.inr rfl, fun t ht => ?_⟩
    by_contra hc
    obtain ⟨z, hz, hz0⟩ := (hI.isPreconnected.image g hg).ordConnected.out
      (mem_image_of_mem g hs) (mem_image_of_mem g ht) ⟨hs0, by linarith⟩
    exact h0 z hz hz0

/-- Reflection of the parameter. -/
lemma PreCurve.reflect {r : ℝ} {b x b' x' : ℝ → ℝ} {I E : Set ℝ} (H : PreCurve r b x b' x' I E) :
    PreCurve r (fun t => b (1 - t)) (fun t => x (1 - t)) (fun t => -b' (1 - t))
      (fun t => -x' (1 - t)) ((fun t => 1 - t) ⁻¹' I) ((fun t => 1 - t) ⁻¹' E) where
  isOpen := H.isOpen.preimage (by fun_prop)
  countable := H.countable.preimage_of_injOn sub_right_injective.injOn
  hasDeriv_base t ht := by
    have h1 := (H.hasDeriv_base _ ht).comp t ((hasDerivAt_id' t).const_sub 1)
    rw [mul_neg, mul_one] at h1
    exact h1
  hasDeriv_start t ht := by
    have h1 := (H.hasDeriv_start _ ht).comp t ((hasDerivAt_id' t).const_sub 1)
    rw [mul_neg, mul_one] at h1
    exact h1
  cont_base := (H.cont_base.comp (f := fun t => 1 - t) (by fun_prop) fun _ ht => ht).neg
  cont_start := (H.cont_start.comp (f := fun t => 1 - t) (by fun_prop) fun _ ht => ht).neg
  one_lt t ht := H.one_lt _ ht
  start t ht := H.start _ ht
  irrational t ht := H.irrational _ ht
  gap t ht htE L := by
    obtain ⟨γ, hγ, U, hU, h⟩ := H.gap _ ht htE L
    refine ⟨γ, hγ, (fun t => 1 - t) ⁻¹' U,
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds hU, h.mono ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨1 - s, hs, rfl⟩

lemma code_reflect {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (u : Fin m → ℝ) (ω : Code m) :
    code r (fun i => 1 - r - u i) ω = 1 - code r u ω := by
  have h1 := ((hasSum_geometric_of_lt_one hr0.le hr1).mul_right (1 - r)).sub
    (summable_code hr0 hr1 u ω).hasSum
  rw [inv_mul_cancel₀ (by linarith)] at h1
  rw [show code r u ω = ∑' i, r ^ i * u (ω i) from rfl, ← h1.tsum_eq]
  exact tsum_congr fun i => by ring

lemma ExpSep.reflect {r : ℝ} {u : Fin m → ℝ} (h : ExpSep r u) :
    ExpSep r fun i => 1 - r - u i := by
  obtain ⟨c, hc0, hc1, h⟩ := h
  refine ⟨c, hc0, hc1, h.mono fun n hn v w hvw => (hn w v hvw.symm).trans_eq ?_⟩
  congr 1
  simp only [psum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

section

variable {p u : Fin m → ℝ} {r : ℝ} (hp : Weights p) (hr0 : 0 < r) (hr1 : r < 1) (hm : 2 ≤ m)
  (hu : Function.Injective u) (hmaps : ∀ i, 0 ≤ u i ∧ r + u i ≤ 1) (hsep : ExpSep r u)
  (hSh : ShmerkinConvolution)
include hp hr0 hr1 hm hu hmaps hsep hSh

/-- The theorem for a monotone family; `σ` is the direction. -/
theorem ae_monotone {b x b' x' : ℝ → ℝ} {I E : Set ℝ} (H : PreCurve r b x b' x' I E) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h1 : ∀ t ∈ I, 0 ≤ σ * b' t) (h2 : ∀ t ∈ I, 0 ≤ σ * x' t)
    (h3 : ∀ t ∈ I, 0 < σ * (x' t + b' t * x t)) : ∀ᵐ t ∂(ssLaw p r u), t ∈ I →
      Equidistributes (fun n => (greedy (b t))^[n] (x t)) (parry (b t)) := by
  refine ae_ssLaw hp hr0 hr1 u ?_
  rcases hσ with rfl | rfl
  · exact ae_curve hp hr0 hr1 hm hu hmaps hsep hSh
      { H with
        base_nonneg := fun t ht => by simpa using h1 t ht
        start_nonneg := fun t ht => by simpa using h2 t ht
        nondeg := fun t ht => by simpa using h3 t ht }
  · have key := ae_curve hp hr0 hr1 hm (u := fun i => 1 - r - u i)
      (fun i j hij => hu (by simpa using hij))
      (fun i => ⟨by linarith [(hmaps i).2], by linarith [(hmaps i).1]⟩) hsep.reflect hSh
      { H.reflect with
        base_nonneg := fun t ht => by simpa using h1 _ ht
        start_nonneg := fun t ht => by simpa using h2 _ ht
        nondeg := fun t ht => by have := h3 _ ht; linarith }
    filter_upwards [key] with ω hω hI
    rw [code_reflect hr0 hr1] at hω
    simpa [orb] using hω (by simpa using hI)

/-- **Parameter theorem, fixed base.** -/
theorem parameter_fixed_base {b : ℝ} (hb : 1 < b) (hirr : Irrational (Real.log b / Real.log r))
    {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected) {x : ℝ → ℝ} (hx : ContDiffOn ℝ 1 x I)
    (hx' : ∀ t ∈ I, deriv x t ≠ 0) (hxI : ∀ t ∈ I, x t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂(ssLaw p r u), t ∈ I →
      Equidistributes (fun n => (greedy b)^[n] (x t)) (parry b) := by
  have hc : ContinuousOn (deriv x) I := hx.continuousOn_deriv_of_isOpen hIo le_rfl
  obtain ⟨σ, hσ, hs⟩ := exists_sign hIc hc hx'
  refine ae_monotone hp hr0 hr1 hm hu hmaps hsep hSh (b := fun _ => b) (b' := fun _ => 0)
    (x' := deriv x) (E := ∅) (σ := σ) ⟨hIo, countable_empty, fun t _ => hasDerivAt_const t b,
      fun t ht => ((hx.differentiableOn one_ne_zero).differentiableAt
        (hIo.mem_nhds ht)).hasDerivAt, continuousOn_const, hc, fun _ _ => hb, hxI,
      fun _ _ _ => hirr, fun t _ _ L => ?_⟩ hσ (by simp) (fun t ht => (hs t ht).le)
    (fun t ht => by simpa using hs t ht)
  obtain ⟨γ, hγ, h⟩ := gap_singleton hb L
  exact ⟨γ, hγ, univ, univ_mem, h.mono (by rintro _ ⟨_, -, rfl⟩; rfl)⟩

/-- **Parameter theorem, variable base.** -/
theorem parameter_variable_base {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected) {b : ℝ → ℝ}
    (hb : ContDiffOn ℝ 1 b I) (hb1 : ∀ t ∈ I, 1 < b t) (hb' : ∀ t ∈ I, deriv b t ≠ 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (b '' I)) (hfm : MonotoneOn f (b '' I))
    (hfI : ∀ s ∈ b '' I, f s ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ t ∂(ssLaw p r u), t ∈ I →
      Equidistributes (fun n => (greedy (b t))^[n] (f (b t))) (parry (b t)) := by
  have hc : ContinuousOn (deriv b) I := hb.continuousOn_deriv_of_isOpen hIo le_rfl
  obtain ⟨σ, hσ, hs⟩ := exists_sign hIc hc hb'
  have hd : ∀ t ∈ I, HasDerivAt b (deriv b t) t := fun t ht =>
    ((hb.differentiableOn one_ne_zero).differentiableAt (hIo.mem_nhds ht)).hasDerivAt
  have hopen : IsOpen (b '' I) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    have h1 := ((hb.contDiffAt (hIo.mem_nhds ht)).hasStrictDerivAt one_ne_zero).map_nhds_eq
      (hb' t ht)
    rw [← h1]; exact image_mem_map (hIo.mem_nhds ht)
  have hfd : ∀ t ∈ I, HasDerivAt f (deriv f (b t)) (b t) := fun t ht =>
    ((hf.differentiableOn one_ne_zero).differentiableAt
      (hopen.mem_nhds (mem_image_of_mem _ ht))).hasDerivAt
  have hfn : ∀ t ∈ I, 0 ≤ deriv f (b t) := fun t ht => by
    have h1 := hfm.derivWithin_nonneg (x := b t)
    rwa [derivWithin_of_isOpen hopen (mem_image_of_mem _ ht)] at h1
  have hinj : InjOn b I := by
    have h1 : InjOn (fun t => σ * b t) I :=
      (strictMonoOn_of_deriv_pos hIc.convex (continuousOn_const.mul hb.continuousOn) fun t ht => by
        rw [hIo.interior_eq] at ht
        exact ((hd t ht).const_mul σ).deriv.symm ▸ hs t ht).injOn
    exact fun s hs t ht hst => h1 hs ht (by simp only [hst])
  set X : Set ℝ := {b | 0 < b ∧ ∃ v, val b v = 1} ∪ range fun q : ℚ => Real.exp (q * Real.log r)
  have hX : X.Countable := countable_exceptional.union (countable_range _)
  have hE : (I ∩ b ⁻¹' X).Countable := by
    refine countable_of_injective_of_countable_image (hinj.mono inter_subset_left) (hX.mono ?_)
    rintro _ ⟨t, ht, rfl⟩; exact ht.2
  refine ae_monotone hp hr0 hr1 hm hu hmaps hsep hSh (x := fun t => f (b t)) (b' := deriv b)
    (x' := fun t => deriv f (b t) * deriv b t) (E := I ∩ b ⁻¹' X) (σ := σ)
    ⟨hIo, hE, hd, fun t ht => (hfd t ht).comp t (hd t ht), hc,
      ((hf.continuousOn_deriv_of_isOpen hopen le_rfl).comp hb.continuousOn
        (mapsTo_image _ _)).mul hc, hb1,
      fun t ht => Ioc_subset_Icc_self (hfI _ (mem_image_of_mem _ ht)), fun t ht htE => ?_,
      fun t ht htE L => ?_⟩ hσ (fun t ht => (hs t ht).le) (fun t ht => ?_) (fun t ht => ?_)
  · rintro ⟨q, hq⟩
    refine htE ⟨ht, Or.inr ⟨q, ?_⟩⟩
    have hl : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
    rw [eq_div_iff hl] at hq
    simp only [hq]
    exact Real.exp_log (by linarith [hb1 t ht])
  · have h1 : ∀ v, val (b t) v ≠ 1 := fun v hv =>
      htE ⟨ht, Or.inl ⟨by linarith [hb1 t ht], v, hv⟩⟩
    obtain ⟨γ, hγ, U, hU, h⟩ := gap_nhds (hb1 t ht) h1 L
    exact ⟨γ, hγ, b ⁻¹' U, (hd t ht).continuousAt.preimage_mem_nhds hU,
      h.mono (image_preimage_subset _ _)⟩
  · have := mul_nonneg (hfn t ht) (hs t ht).le
    linarith
  · have h1 := mul_nonneg (hfn t ht) (hs t ht).le
    have h2 := mul_pos (hs t ht) (hfI _ (mem_image_of_mem b ht)).1
    linarith

end

end BugeaudCantorSelfNormal
