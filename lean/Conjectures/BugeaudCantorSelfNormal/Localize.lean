import Conjectures.BugeaudCantorSelfNormal.Core
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From localized families to a parameter interval

A continuously differentiable family on an open interval is covered by countably many prefix
intervals on which the localized theorem applies.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {m : ℕ}

/-- A family of bases `b` and starting points `x` on `I`, with derivatives `b'` and `x'`, and with
the arithmetic conditions outside a countable set `E`. -/
structure PreCurve (r : ℝ) (b x b' x' : ℝ → ℝ) (I E : Set ℝ) : Prop where
  isOpen : IsOpen I
  countable : E.Countable
  hasDeriv_base : ∀ t ∈ I, HasDerivAt b (b' t) t
  hasDeriv_start : ∀ t ∈ I, HasDerivAt x (x' t) t
  cont_base : ContinuousOn b' I
  cont_start : ContinuousOn x' I
  one_lt : ∀ t ∈ I, 1 < b t
  start : ∀ t ∈ I, x t ∈ Icc (0 : ℝ) 1
  irrational : ∀ t ∈ I, t ∉ E → Irrational (Real.log (b t) / Real.log r)
  gap : ∀ t ∈ I, t ∉ E → ∀ L, ∃ γ > 0, ∃ U ∈ 𝓝 t, Gap L γ (b '' U)

/-- A nondecreasing family. -/
structure Curve (r : ℝ) (b x b' x' : ℝ → ℝ) (I E : Set ℝ) : Prop
    extends PreCurve r b x b' x' I E where
  base_nonneg : ∀ t ∈ I, 0 ≤ b' t
  start_nonneg : ∀ t ∈ I, 0 ≤ x' t
  nondeg : ∀ t ∈ I, 0 < x' t + b' t * x t

/-- Uniform differentiability on a compact interval. -/
lemma uniform_deriv {h h' : ℝ → ℝ} {T₀ T₁ : ℝ} (hd : ∀ t ∈ Icc T₀ T₁, HasDerivAt h (h' t) t)
    (hc : ContinuousOn h' (Icc T₀ T₁)) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ t ∈ Icc T₀ T₁,
      ∀ s ∈ Icc T₀ T₁, |t - s| ≤ δ → |h t - h s - h' s * (t - s)| ≤ ε * |t - s| := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ, hδ, fun t ht s hs hts => ?_⟩
  have hsub : uIcc s t ⊆ Icc T₀ T₁ := ordConnected_Icc.uIcc_subset hs ht
  have h1 := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => h z - h' s * z) (f' := fun z => h' z - h' s) (C := ε) (x := s) (y := t)
    (fun z hz => by
      have := (hd z (hsub hz)).sub ((hasDerivAt_id z).const_mul (h' s))
      rw [mul_one] at this
      exact this.hasDerivWithinAt)
    (fun z hz => hu z (hsub hz) s hs ((abs_sub_left_of_mem_uIcc hz).trans hts))
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; ring

/-- The point of `[a, a + l]` with the relative position `y`, cut off outside `[0, 1]`. -/
noncomputable def pos (a l y : ℝ) : ℝ := a + l * (projIcc (0 : ℝ) 1 zero_le_one y : ℝ)

lemma pos_of_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (a l : ℝ) : pos a l y = a + l * y := by
  rw [pos, projIcc_of_mem zero_le_one hy]

lemma pos_mem {a l : ℝ} (hl : 0 < l) (y : ℝ) : pos a l y ∈ Icc a (a + l) := by
  have h := (projIcc (0 : ℝ) 1 zero_le_one y).2
  exact ⟨le_add_of_nonneg_right (mul_nonneg hl.le h.1), by
    rw [pos]; linarith [mul_le_of_le_one_right hl.le h.2]⟩

/-- Restriction to a prefix interval. -/
lemma family_restrict {b x b' x' : ℝ → ℝ} {T₀ T₁ A B D κ a l : ℝ} (hA : 1 < A) (hD : 0 ≤ D)
    (hκ : 0 < κ) (hl0 : 0 < l) (hl1 : l ≤ 1) (hal : Icc a (a + l) ⊆ Icc T₀ T₁)
    (hdb : ∀ t ∈ Icc T₀ T₁, HasDerivAt b (b' t) t) (hdx : ∀ t ∈ Icc T₀ T₁, HasDerivAt x (x' t) t)
    (hcb : ContinuousOn b' (Icc T₀ T₁)) (hcx : ContinuousOn x' (Icc T₀ T₁))
    (hb : ∀ t ∈ Icc T₀ T₁, b t ∈ Icc A B) (hx : ∀ t ∈ Icc T₀ T₁, x t ∈ Icc (0 : ℝ) 1)
    (hb' : ∀ t ∈ Icc T₀ T₁, b' t ∈ Icc 0 D) (hx' : ∀ t ∈ Icc T₀ T₁, x' t ∈ Icc 0 D)
    (hn : ∀ t ∈ Icc T₀ T₁, κ ≤ x' t + b' t * x t) :
    Family (fun y => b (pos a l y)) (fun y => x (pos a l y)) (fun y => l * b' (pos a l y))
      (fun y => l * x' (pos a l y)) A B D (l * κ) := by
  have hm : ∀ y, pos a l y ∈ Icc T₀ T₁ := fun y => hal (pos_mem hl0 y)
  have hsub : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, pos a l y - pos a l s = l * (y - s) := by
    intro y hy s hs; rw [pos_of_mem hy, pos_of_mem hs]; ring
  have habs : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |pos a l y - pos a l s| ≤ |y - s| := by
    intro y hy s hs
    rw [hsub y hy s hs, abs_mul, abs_of_pos hl0]
    exact mul_le_of_le_one_left (abs_nonneg _) hl1
  have hmono : ∀ {h h' : ℝ → ℝ}, (∀ t ∈ Icc T₀ T₁, HasDerivAt h (h' t) t) →
      (∀ t ∈ Icc T₀ T₁, h' t ∈ Icc 0 D) → MonotoneOn (fun y => h (pos a l y)) (Icc 0 1) := by
    intro h h' hd h0 y hy s hs hys
    have h1 : MonotoneOn h (Icc T₀ T₁) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (h0 t (interior_subset ht)).1)
    refine h1 (hm y) (hm s) (sub_nonneg.1 ?_)
    rw [hsub s hs y hy]; exact mul_nonneg hl0.le (sub_nonneg.2 hys)
  have hlip : ∀ {h h' : ℝ → ℝ}, (∀ t ∈ Icc T₀ T₁, HasDerivAt h (h' t) t) →
      (∀ t ∈ Icc T₀ T₁, h' t ∈ Icc 0 D) → ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        |h (pos a l y) - h (pos a l s)| ≤ D * |y - s| := by
    intro h h' hd h0 y hy s hs
    have h1 := (convex_Icc T₀ T₁).norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h')
      (C := D) (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_of_nonneg (h0 t ht).1]; exact (h0 t ht).2) (hm s) (hm y)
    exact h1.trans (mul_le_mul_of_nonneg_left (habs y hy s hs) hD)
  have hder : ∀ {h' : ℝ → ℝ}, (∀ t ∈ Icc T₀ T₁, h' t ∈ Icc 0 D) → ∀ y ∈ Icc (0 : ℝ) 1,
      l * h' (pos a l y) ∈ Icc 0 D := fun h0 y _ =>
    ⟨mul_nonneg hl0.le (h0 _ (hm y)).1,
      (mul_le_of_le_one_left (h0 _ (hm y)).1 hl1).trans (h0 _ (hm y)).2⟩
  refine ⟨hA, fun y _ => hb _ (hm y), fun y _ => hx _ (hm y), hmono hdb hb', hmono hdx hx', hD,
    hlip hdb hb', hlip hdx hx', hder hb', hder hx', fun ε hε => ?_, by positivity, fun y _ => ?_⟩
  · obtain ⟨δ₁, hδ₁, h1⟩ := uniform_deriv hdb hcb hε
    obtain ⟨δ₂, hδ₂, h2⟩ := uniform_deriv hdx hcx hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy s hs hys => ?_⟩
    have h3 := habs y hy s hs
    have h4 := h1 _ (hm y) _ (hm s) (h3.trans (hys.trans (min_le_left _ _)))
    have h5 := h2 _ (hm y) _ (hm s) (h3.trans (hys.trans (min_le_right _ _)))
    have h6 := mul_le_mul_of_nonneg_left h3 hε.le
    have e1 : ∀ d : ℝ, l * d * (y - s) = d * (pos a l y - pos a l s) := fun d => by
      rw [hsub y hy s hs]; ring
    rw [e1, e1]
    exact ⟨h4.trans h6, h5.trans h6⟩
  · have := mul_le_mul_of_nonneg_left (hn _ (hm y)) hl0.le
    linarith

section

variable {p u : Fin m → ℝ} {r : ℝ} (hp : Weights p) (hr0 : 0 < r) (hr1 : r < 1) (hm : 2 ≤ m)
  (hu : Function.Injective u)
include hp hr0 hr1 hm hu

/-- Countable sets of parameters are null. -/
lemma ae_code_notMem {E : Set ℝ} (hE : E.Countable) : ∀ᵐ ω ∂(codeLaw p), code r u ω ∉ E := by
  have := isProbabilityMeasure_ssLaw hp r u
  obtain ⟨C, α, hC, hα, -, h⟩ := exists_frostman hp hr0 hr1 hm hu
  have h1 : ∀ x : ℝ, ssLaw p r u {x} = 0 := fun x => by
    have := h x 0 le_rfl
    rwa [add_zero, Icc_self, Real.zero_rpow hα.ne', mul_zero, ENNReal.ofReal_zero,
      nonpos_iff_eq_zero] at this
  have h2 : ssLaw p r u E = 0 := by
    rw [← biUnion_of_singleton E]
    exact (measure_biUnion_null_iff hE).2 fun x _ => h1 x
  rw [ssLaw_apply _ _ _ hE.measurableSet] at h2
  exact measure_eq_zero_iff_ae_notMem.1 h2

variable (hmaps : ∀ i, 0 ≤ u i ∧ r + u i ≤ 1) (hsep : ExpSep r u) (hSh : ShmerkinConvolution)
include hmaps hsep hSh

/-- The localized theorem near a parameter outside the exceptional set. -/
lemma ae_local {b x b' x' : ℝ → ℝ} {I E : Set ℝ} (H : Curve r b x b' x' I E) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (htE : t₀ ∉ E) : ∃ U ∈ 𝓝 t₀, ∀ a l : ℝ, 0 < l → l ≤ 1 → Icc a (a + l) ⊆ U →
      ∀ᵐ ω ∂(codeLaw p), Equidistributes (fun n => orb b x n (a + l * code r u ω))
        (parry (b (a + l * code r u ω))) := by
  have hP := isProbabilityMeasure_ssLaw hp r u
  obtain ⟨d, hd, hdI⟩ := Metric.isOpen_iff.1 H.isOpen t₀ ht₀
  set K := Icc (t₀ - d / 2) (t₀ + d / 2) with hK
  have hKI : K ⊆ I := fun t ht => hdI (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hKn : K ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hKne : K.Nonempty := ⟨t₀, mem_of_mem_nhds hKn⟩
  have hbc : ContinuousOn b K := fun t ht =>
    (H.hasDeriv_base t (hKI ht)).continuousAt.continuousWithinAt
  have hxc : ContinuousOn x K := fun t ht =>
    (H.hasDeriv_start t (hKI ht)).continuousAt.continuousWithinAt
  have hbc' := H.cont_base.mono hKI
  have hxc' := H.cont_start.mono hKI
  obtain ⟨tA, htA, hA⟩ := isCompact_Icc.exists_isMinOn hKne hbc
  obtain ⟨tB, -, hB⟩ := isCompact_Icc.exists_isMaxOn hKne hbc
  obtain ⟨t₁, ht₁, hD1⟩ := isCompact_Icc.exists_isMaxOn hKne hbc'
  obtain ⟨t₂, -, hD2⟩ := isCompact_Icc.exists_isMaxOn hKne hxc'
  obtain ⟨t₃, ht₃, hκ⟩ := isCompact_Icc.exists_isMinOn hKne (hxc'.add (hbc'.mul hxc))
  have hA1 := H.one_lt tA (hKI htA)
  set A := b tA with hAdef
  set D := max (b' t₁) (x' t₂) with hDdef
  have hD0 : 0 ≤ D := (H.base_nonneg _ (hKI ht₁)).trans (le_max_left _ _)
  obtain ⟨C, α, hC, hα, -, hfro⟩ := exists_frostman hp hr0 hr1 hm hu
  -- the delay
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 16 * (C * (4 / r * (A⁻¹) ^ L) ^ α) < 1 := by
    have h1 : Tendsto (fun h : ℕ => (A⁻¹) ^ h) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hA1)
    have h3 := ((h1.const_mul (4 / r)).rpow_const (p := α) (Or.inr hα.le))
    rw [mul_zero, Real.zero_rpow hα.ne'] at h3
    have h4 := (h3.const_mul C).const_mul 16
    rw [mul_zero, mul_zero] at h4
    exact (h4.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨γ, hγ, V, hV, hgap⟩ := H.gap t₀ ht₀ htE L
  set s := D * (1 + (A - 1)⁻¹) with hs
  have hs0 : 0 ≤ s := mul_nonneg hD0 (by
    have : 0 ≤ (A - 1)⁻¹ := inv_nonneg.2 (by linarith)
    linarith)
  set c := min (1 / 2) (γ / (s + 1) / 2) with hc
  have hc0 : 0 < c := by positivity
  have hsc : s * c < γ := by
    have h1 : c ≤ γ / (s + 1) / 2 := min_le_right _ _
    have h2 : (s + 1) * c ≤ γ / 2 := by
      calc _ ≤ (s + 1) * (γ / (s + 1) / 2) := by gcongr
        _ = γ / 2 := by field_simp
    linarith
  refine ⟨K ∩ V, inter_mem hKn hV, fun a l hl0 hl1 hal => ?_⟩
  have F := family_restrict (b := b) (x := x) (b' := b') (x' := x') (T₀ := t₀ - d / 2)
    (T₁ := t₀ + d / 2) (A := A) (B := b tB) (D := D) (κ := x' t₃ + b' t₃ * x t₃) hA1 hD0
    (H.nondeg _ (hKI ht₃)) hl0 hl1 (hal.trans inter_subset_left)
    (fun t ht => H.hasDeriv_base t (hKI ht)) (fun t ht => H.hasDeriv_start t (hKI ht)) hbc' hxc'
    (fun t ht => ⟨hA ht, hB ht⟩) (fun t ht => H.start t (hKI ht))
    (fun t ht => ⟨H.base_nonneg t (hKI ht), (hD1 ht).trans (le_max_left _ _)⟩)
    (fun t ht => ⟨H.start_nonneg t (hKI ht), (hD2 ht).trans (le_max_right _ _)⟩)
    (fun t ht => hκ ht)
  have hpm : Continuous (pos a l) :=
    continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc))
  have hmem : ∀ y, pos a l y ∈ K ∩ V := fun y => hal (pos_mem hl0 y)
  have S : Setup p u r (fun y => b (pos a l y)) (fun y => x (pos a l y))
      (fun y => l * b' (pos a l y)) (fun y => l * x' (pos a l y)) A (b tB) D
      (l * (x' t₃ + b' t₃ * x t₃)) c C α L γ :=
    { weights := hp, r_pos := hr0, r_lt := hr1, maps := hmaps, family := F, c_pos := hc0
      c_lt := (min_le_left _ _).trans_lt (by norm_num)
      C_nonneg := by linarith, α_pos := hα, power := hfro
      gap := hgap.mono (by rintro _ ⟨y, -, rfl⟩; exact mem_image_of_mem _ (hmem y).2)
      small := hsc, contract := hL.le
      meas_base := (hbc.comp_continuous hpm fun y => (hmem y).1).measurable
      meas_start := (hxc.comp_continuous hpm fun y => (hmem y).1).measurable }
  have hE' : ((fun y => a + l * y) ⁻¹' E).Countable := H.countable.preimage_of_injOn
    (Function.Injective.injOn fun y z h => by simpa [hl0.ne'] using h)
  have hcode := fun ω => code_mem hr0 hr1 u hmaps ω
  have key := S.ae_equidistributes hSh hm hu hsep (by
    filter_upwards [ae_code_notMem hp hr0 hr1 hm hu hE'] with ω hω
    refine H.irrational _ (hKI (hmem _).1) ?_
    rw [pos_of_mem (hcode ω)]; exact hω)
  filter_upwards [key] with ω hω
  simpa only [orb, pos_of_mem (hcode ω)] using hω

/-- **The theorem for a nondecreasing family**, for almost every coding. -/
theorem ae_curve {b x b' x' : ℝ → ℝ} {I E : Set ℝ} (H : Curve r b x b' x' I E) :
    ∀ᵐ ω ∂(codeLaw p), code r u ω ∈ I →
      Equidistributes (fun n => orb b x n (code r u ω)) (parry (b (code r u ω))) := by
  have hP := hp.isProbabilityMeasure_code
  have h1 : ∀ᵐ ω ∂(codeLaw p), ∀ (k : ℕ) (w : Fin k → Fin m),
      (∀ᵐ ω' ∂(codeLaw p), Equidistributes
        (fun n => orb b x n (psum r u w + r ^ k * code r u ω'))
        (parry (b (psum r u w + r ^ k * code r u ω')))) →
      Equidistributes (fun n => orb b x n (psum r u w + r ^ k * code r u (shift k ω)))
        (parry (b (psum r u w + r ^ k * code r u (shift k ω)))) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun w => ?_
    by_cases hw : ∀ᵐ ω' ∂(codeLaw p), Equidistributes
        (fun n => orb b x n (psum r u w + r ^ k * code r u ω'))
        (parry (b (psum r u w + r ^ k * code r u ω')))
    · have h2 := hw
      rw [← map_shift hp k] at h2
      filter_upwards [ae_of_ae_map (measurable_shift k).aemeasurable h2] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hw
  filter_upwards [h1, ae_code_notMem hp hr0 hr1 hm hu H.countable] with ω hω hωE hωI
  obtain ⟨U, hU, h2⟩ := ae_local hp hr0 hr1 hm hu hmaps hsep hSh H hωI hωE
  obtain ⟨e, he, heU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).eventually
    (gt_mem_nhds he)).exists
  have h3 := hω k (pre k ω) (h2 _ _ (by positivity) (pow_le_one₀ hr0.le hr1.le) fun t ht => heU ?_)
  · rwa [← code_split hr0 hr1 u ω k] at h3
  · have h4 := code_mem_ivl hr0 hr1 hmaps k ω
    rw [Metric.mem_ball, Real.dist_eq]
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hk
    · linarith [ht.1, h4.2, show lft r u k ω = psum r u (pre k ω) from rfl]
    · linarith [ht.2, h4.1, show lft r u k ω = psum r u (pre k ω) from rfl]

end

end BugeaudCantorSelfNormal
