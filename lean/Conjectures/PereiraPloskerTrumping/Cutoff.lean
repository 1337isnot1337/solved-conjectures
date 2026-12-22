module

public import Conjectures.PereiraPloskerTrumping.Plancherel
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Low-frequency cutoffs and their primitives -/

@[expose] public section

open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ContDiff

namespace PereiraPloskerTrumping

/-- A smooth cutoff at scale `b`: one on `[-b/2, b/2]` and zero outside `(-b, b)`. -/
structure Cutoff (b : ℝ) where
  /-- The function. -/
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  one : ∀ x, |x| ≤ b / 2 → f x = 1
  zero : ∀ x, b ≤ |x| → f x = 0
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1

lemma exists_cutoff {b : ℝ} (hb : 0 < b) : Nonempty (Cutoff b) := by
  let B : ContDiffBump (0 : ℝ) := ⟨b / 2, b, by linarith, by linarith⟩
  refine ⟨⟨B, B.contDiff, fun x hx => B.one_of_mem_closedBall ?_, fun x hx => B.zero_of_le_dist ?_,
    fun x => B.nonneg, fun x => B.le_one⟩⟩
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hx
  · rw [dist_zero_right, Real.norm_eq_abs]; exact hx

namespace Cutoff

variable {b : ℝ} (χ : Cutoff b)

lemma compact : HasCompactSupport χ.f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -b) (b := b)) fun x hx => by
    by_contra h
    exact hx (χ.zero x (by by_contra h'; exact h (abs_le.1 (not_le.1 h').le)))

/-- The cutoff as a complex Schwartz function. -/
noncomputable def sch : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => (χ.f x : ℂ))
    (χ.compact.comp_left (g := Complex.ofReal) rfl) (Complex.ofRealCLM.contDiff.comp χ.smooth)

lemma sch_apply (x : ℝ) : χ.sch x = χ.f x := rfl

/-- The Fourier transform of the cutoff. -/
noncomputable def p (t : ℝ) : ℂ := 𝓕 (χ.sch : ℝ → ℂ) t

lemma p_eq : χ.p = ((𝓕 χ.sch : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
  rw [fourier_coe]; rfl

lemma p_continuous : Continuous χ.p := by rw [p_eq]; exact (𝓕 χ.sch).continuous

lemma p_integrable : Integrable χ.p := by rw [p_eq]; exact (𝓕 χ.sch).integrable

lemma p_decay : ∃ C, 0 < C ∧ ∀ t, ‖χ.p t‖ ≤ C * ((1 + t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) := by
  obtain ⟨C0, h0, H0⟩ := (𝓕 χ.sch).decay 0 0
  obtain ⟨C4, h4, H4⟩ := (𝓕 χ.sch).decay 4 0
  refine ⟨2 * (C0 + C4), by positivity, fun t => ?_⟩
  have a0 := H0 t
  have a4 := H4 t
  rw [norm_iteratedFDeriv_zero, ← p_eq] at a0 a4
  rw [pow_zero, one_mul] at a0
  have e : ‖t‖ ^ 4 = t ^ 4 := by
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  rw [e] at a4
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (χ.p t), mul_nonneg (norm_nonneg (χ.p t)) (sq_nonneg (t ^ 2 - 1))]

lemma p_total (hb : 0 < b) : ∫ t, χ.p t = 1 := by
  have h := χ.sch.continuous.fourierInv_fourier_eq χ.sch.integrable χ.p_integrable
  have h1 := congrFun h 0
  rw [Real.fourierInv_eq, sch_apply, χ.one 0 (by rw [abs_zero]; linarith)] at h1
  simpa [p] using h1

/-- The primitive of the transform of the cutoff. -/
noncomputable def P (x : ℝ) : ℂ := ∫ t in Iic x, χ.p t

lemma P_hasDerivAt (x : ℝ) : HasDerivAt χ.P (χ.p x) x := by
  have h : χ.P = fun x => (∫ t in (0 : ℝ)..x, χ.p t) + χ.P 0 := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic χ.p_integrable.integrableOn
      χ.p_integrable.integrableOn]
    simp [P]
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (χ.p_continuous.intervalIntegrable _ _)
    (χ.p_continuous.stronglyMeasurableAtFilter _ _) χ.p_continuous.continuousAt).add_const _

lemma P_continuous : Continuous χ.P :=
  continuous_iff_continuousAt.2 fun x => (χ.P_hasDerivAt x).continuousAt

lemma P_bound : ∃ C, ∀ x, ‖χ.P x‖ ≤ C :=
  ⟨∫ t, ‖χ.p t‖, fun _ => (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral χ.p_integrable.norm (Eventually.of_forall fun _ => norm_nonneg _))⟩

lemma tail_bound {C : ℝ} (hC : 0 < C)
    (h : ∀ t, ‖χ.p t‖ ≤ C * ((1 + t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹)) (x : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hx : ∀ t ∈ S, x ^ 2 ≤ t ^ 2) :
    ‖∫ t in S, χ.p t‖ ≤ C * Real.pi * (1 + x ^ 2)⁻¹ := by
  have hi : Integrable fun t : ℝ => C * (1 + x ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  calc ‖∫ t in S, χ.p t‖ ≤ ∫ t in S, C * (1 + x ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ := by
        refine norm_integral_le_of_norm_le hi.integrableOn ?_
        filter_upwards [ae_restrict_mem hS] with t ht
        refine (h t).trans ?_
        have := hx t ht
        rw [mul_assoc]
        gcongr
    _ ≤ ∫ t, C * (1 + x ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ :=
        setIntegral_le_integral hi (Eventually.of_forall fun _ => by positivity)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

/-- The Heaviside function minus the primitive. -/
noncomputable def H (x : ℝ) : ℂ := (if 0 ≤ x then 1 else 0) - χ.P x

lemma H_integrable (hb : 0 < b) : Integrable χ.H := by
  obtain ⟨C, hC, h⟩ := χ.p_decay
  refine (integrable_inv_one_add_sq.const_mul (C * Real.pi)).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · refine Measurable.aestronglyMeasurable (Measurable.sub ?_ χ.P_continuous.measurable)
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  · unfold H
    by_cases hx : 0 ≤ x
    · have h1 := intervalIntegral.integral_Iic_add_Ioi (b := x) χ.p_integrable.integrableOn
        χ.p_integrable.integrableOn
      rw [χ.p_total hb] at h1
      have h2 : (1 : ℂ) - χ.P x = ∫ t in Ioi x, χ.p t := by rw [← h1]; simp [P]
      rw [ite_eq_left hx, h2]
      refine χ.tail_bound hC h x measurableSet_Ioi fun t ht => ?_
      have ht : x < t := ht
      nlinarith
    · rw [ite_eq_right hx, zero_sub, norm_neg]
      refine χ.tail_bound hC h x measurableSet_Iic fun t ht => ?_
      have ht : t ≤ x := ht
      nlinarith

lemma P_atBot : Tendsto χ.P atBot (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := χ.p_decay
  refine squeeze_zero_norm' (a := fun x : ℝ => C * Real.pi * (1 + x ^ 2)⁻¹) ?_ ?_
  · filter_upwards [eventually_le_atBot 0] with x hx
    refine χ.tail_bound hC h x measurableSet_Iic fun t ht => ?_
    have ht : t ≤ x := ht
    nlinarith
  · have h1 : Tendsto (fun x : ℝ => 1 + x ^ 2) atBot atTop :=
      tendsto_atTop_add_const_left _ _ (((tendsto_pow_atTop (two_ne_zero)).comp
        tendsto_neg_atBot_atTop).congr fun x => by simp)
    simpa using (h1.inv_tendsto_atTop).const_mul (C * Real.pi)

/-! ### Annular pieces -/

/-- The annular cutoff at frequency scale `1 / c`. -/
noncomputable def rho (c x : ℝ) : ℝ := χ.f (c * x) - χ.f (2 * c * x)

lemma rho_smooth (c : ℝ) : ContDiff ℝ ∞ (χ.rho c) := by
  have h := χ.smooth
  unfold rho; fun_prop

lemma rho_far (hb : 0 < b) {c x : ℝ} (hc : 0 < c) (h : b / c ≤ |x|) : χ.rho c x = 0 := by
  rw [div_le_iff₀ hc] at h
  have h1 : |c * x| = |x| * c := by rw [abs_mul, abs_of_pos hc, mul_comm]
  have h2 : |2 * c * x| = 2 * (|x| * c) := by rw [abs_mul, abs_of_pos (by positivity)]; ring
  rw [rho, χ.zero _ (by rw [h1]; exact h), χ.zero _ (by rw [h2]; linarith), sub_zero]

lemma rho_near {c x : ℝ} (hc : 0 < c) (h : |x| ≤ b / (4 * c)) : χ.rho c x = 0 := by
  rw [le_div_iff₀ (by positivity)] at h
  have h1 : |c * x| = |x| * c := by rw [abs_mul, abs_of_pos hc, mul_comm]
  have h2 : |2 * c * x| = 2 * (|x| * c) := by rw [abs_mul, abs_of_pos (by positivity)]; ring
  have := abs_nonneg x
  have h3 : 0 ≤ |x| * c := by positivity
  rw [rho, χ.one _ (by rw [h1]; linarith), χ.one _ (by rw [h2]; linarith), sub_self]

lemma rho_abs_le (c x : ℝ) : |χ.rho c x| ≤ 1 := by
  rw [rho, abs_le]
  constructor <;> linarith [χ.nonneg (c * x), χ.le_one (c * x), χ.nonneg (2 * c * x),
    χ.le_one (2 * c * x)]

lemma exists_deriv_bound : ∃ M, 0 ≤ M ∧ ∀ c, 0 < c → ∀ x, |deriv (χ.rho c) x| ≤ c * M := by
  have hd : Differentiable ℝ χ.f := χ.smooth.differentiable (by simp)
  obtain ⟨M, hM⟩ := (χ.smooth.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.compact.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨3 * M, by positivity, fun c hc x => ?_⟩
  have e : ∀ k : ℝ, HasDerivAt (fun x => χ.f (k * x)) (deriv χ.f (k * x) * k) x := fun k => by
    have h1 : HasDerivAt (fun x : ℝ => k * x) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    exact (hd (k * x)).hasDerivAt.comp x h1
  have h := (e c).sub (e (2 * c))
  have h' : deriv (χ.rho c) x = deriv χ.f (c * x) * c - deriv χ.f (2 * c * x) * (2 * c) := h.deriv
  rw [h']
  have b1 := hM (c * x)
  have b2 := hM (2 * c * x)
  rw [Real.norm_eq_abs] at b1 b2
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (by positivity : 0 < 2 * c)]
  nlinarith

/-- The annular cutoff divided by `-2πix`. -/
noncomputable def sig (c x : ℝ) : ℂ := χ.rho c x / (-2 * Real.pi * Complex.I * x)

lemma sig_smooth (hb : 0 < b) {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (χ.sig c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · have : χ.sig c =ᶠ[𝓝 x] fun _ => 0 := by
      have hpos : 0 < b / (4 * c) := by positivity
      filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
      rw [hx, mem_ball_zero_iff, Real.norm_eq_abs] at hy
      rw [sig, χ.rho_near hc hy.le]; simp
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiffAt ℝ ∞ (fun x => (χ.rho c x : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp (χ.rho_smooth c)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun x : ℝ => (-2 * Real.pi * Complex.I * x : ℂ)) x :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffAt
    have h3 := h1.mul (h2.inv (by simp [hx, Real.pi_ne_zero]))
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun y => div_eq_mul_inv _ _)

lemma compact_of_far {f : ℝ → ℂ} {r : ℝ} (h : ∀ x, r ≤ |x| → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) fun x hx => by
    by_contra h'
    exact hx (h x (by by_contra h2; exact h' (abs_le.1 (not_le.1 h2).le)))

lemma sig_far (hb : 0 < b) {c x : ℝ} (hc : 0 < c) (h : b / c ≤ |x|) : χ.sig c x = 0 := by
  rw [sig, χ.rho_far hb hc h]; simp

lemma sig_integrable (hb : 0 < b) {c : ℝ} (hc : 0 < c) : Integrable (χ.sig c) :=
  (χ.sig_smooth hb hc).continuous.integrable_of_hasCompactSupport
    (compact_of_far fun _ h => χ.sig_far hb hc h)

lemma rho_fourier {c : ℝ} (hc : 0 < c) (t : ℝ) :
    𝓕 (fun x => (χ.rho c x : ℂ)) t = (c : ℂ)⁻¹ * χ.p (t / c) - (2 * c : ℂ)⁻¹ * χ.p (t / (2 * c)) := by
  have key : ∀ k : ℝ, 0 < k → 𝓕 (fun x => (χ.f (k * x) : ℂ)) t = (k : ℂ)⁻¹ * χ.p (t / k) := by
    intro k hk
    rw [Real.fourier_real_eq, p, Real.fourier_real_eq]
    have := Measure.integral_comp_mul_left
      (fun v => Real.fourierChar (-(v * (t / k))) • (χ.f v : ℂ)) k
    rw [abs_of_pos (inv_pos.2 hk), Complex.real_smul] at this
    rw [Complex.ofReal_inv] at this
    simp only [sch_apply]
    rw [← this]
    congr 1; funext v
    rw [show k * v * (t / k) = v * t by field_simp]
  have hi : ∀ k : ℝ, 0 < k → Integrable fun x => (χ.f (k * x) : ℂ) := fun k hk =>
    χ.sch.integrable.comp_mul_left' hk.ne'
  have h2 := key (2 * c) (by positivity)
  push_cast at h2
  rw [← key c hc, ← h2]
  simp only [rho, Complex.ofReal_sub]
  rw [Real.fourier_real_eq, Real.fourier_real_eq, Real.fourier_real_eq, ← integral_sub]
  · simp only [smul_sub]
  · simpa only [mul_comm] using! (Real.fourierIntegral_convergent_iff t).2 (hi c hc)
  · simpa only [mul_comm] using! (Real.fourierIntegral_convergent_iff t).2
      (hi (2 * c) (by positivity))

/-- The transform of `rho / (-2πix)` is a difference of dilated primitives. -/
lemma sig_fourier (hb : 0 < b) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    𝓕 (χ.sig c) t = χ.P (t / c) - χ.P (t / (2 * c)) := by
  set D : ℝ → ℂ := fun t => χ.P (t / c) - χ.P (t / (2 * c)) - 𝓕 (χ.sig c) t with hD
  have hPd : ∀ k : ℝ, ∀ t, HasDerivAt (fun t => χ.P (t / k)) ((k : ℂ)⁻¹ * χ.p (t / k)) t := by
    intro k t
    have h1 : HasDerivAt (fun t : ℝ => t / k) (1 / k) t := (hasDerivAt_id t).div_const k
    have := (χ.P_hasDerivAt (t / k)).scomp t h1
    refine this.congr_deriv ?_
    rw [Complex.real_smul]; push_cast; ring
  have hcs : HasCompactSupport (χ.sig c) := compact_of_far fun _ h => χ.sig_far hb hc h
  have hsc := (χ.sig_smooth hb hc).continuous
  have hxi : Integrable fun x : ℝ => x • χ.sig c x :=
    (continuous_id.smul hsc).integrable_of_hasCompactSupport hcs.smul_left
  have hd : ∀ t, HasDerivAt D 0 t := by
    intro t
    have h1 := Real.hasDerivAt_fourier (χ.sig_integrable hb hc) hxi t
    have e : (fun x : ℝ => (-2 * Real.pi * Complex.I * x : ℂ) • χ.sig c x) =
        fun x => (χ.rho c x : ℂ) := by
      funext x
      by_cases hx : x = 0
      · subst hx
        rw [χ.rho_near hc (by simp only [abs_zero]; positivity)]; simp
      · rw [smul_eq_mul, sig]
        refine mul_div_cancel₀ _ ?_
        simp [hx, Real.pi_ne_zero]
    rw [e, χ.rho_fourier hc] at h1
    have h2 := ((hPd c t).sub (hPd (2 * c) t)).sub h1
    refine h2.congr_deriv ?_
    push_cast; ring
  have hconst : ∀ s, D s = D t := fun s =>
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s t
  have hlim : Tendsto D atBot (𝓝 0) := by
    have h1 : ∀ k : ℝ, 0 < k → Tendsto (fun t => χ.P (t / k)) atBot (𝓝 0) := fun k hk =>
      χ.P_atBot.comp (tendsto_id.atBot_div_const hk)
    have h2 : Tendsto (𝓕 (χ.sig c)) atBot (𝓝 0) :=
      (Real.zero_at_infty_fourier (χ.sig c)).mono_left atBot_le_cocompact
    simpa using ((h1 c hc).sub (h1 (2 * c) (by positivity))).sub h2
  have h0 : D t = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (hconst s).symm) hlim
  exact (sub_eq_zero.1 h0).symm

end Cutoff

end PereiraPloskerTrumping
