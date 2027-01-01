import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Coordinates of the collar

For `c ≥ 0` the strip `Om c` is `{0 < Re w, c * Re w < 1}`. The upper boundary line of the slit
strip is given in the parameter `t > 0` by `t / (1 + c t) + i (t + 2 π - κ t)`, where
`κ t = t / (1 + t)`. The map `hh c` sends `(t, δ)` to the point of depth `δ` in the collar above
this line, and `MM c` is its inverse. The point of depth `1` is the lower line, shifted by `2 π i`.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

local notation "π" => Real.pi

/-- The strip. -/
def Om (c : ℝ) : Set ℂ := {w | 0 < w.re ∧ c * w.re < 1}

/-- The parameter `t` of a point of the strip. -/
noncomputable def tt (c : ℝ) (w : ℂ) : ℝ := w.re / (1 - c * w.re)

/-- The coordinates `(t, δ)` of a point of the strip. -/
noncomputable def MM (c : ℝ) (w : ℂ) : ℝ × ℝ :=
  (tt c w, 1 + (w.im - tt c w - 2 * π) * (1 + tt c w) / tt c w)

/-- The point with the coordinates `(t, δ)`. -/
noncomputable def hh (c : ℝ) (x : ℝ × ℝ) : ℂ :=
  ⟨x.1 / (1 + c * x.1), x.1 + 2 * π - x.1 / (1 + x.1) * (1 - x.2)⟩

/-- The complexification of `hh`. -/
noncomputable def hC (c : ℝ) (t δ : ℂ) : ℂ :=
  t / (1 + c * t) + I * (t + 2 * π - t / (1 + t) * (1 - δ))

variable {c : ℝ}

lemma isOpen_Om : IsOpen (Om c) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt (continuous_const.mul continuous_re) continuous_const)

lemma tt_pos {w : ℂ} (hw : w ∈ Om c) : 0 < tt c w := div_pos hw.1 (by linarith [hw.2])

lemma one_add_pos (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + c * t := by positivity

lemma hh_mem (hc : 0 ≤ c) {x : ℝ × ℝ} (hx : 0 < x.1) : hh c x ∈ Om c := by
  have h := one_add_pos hc hx.le
  refine ⟨div_pos hx h, ?_⟩
  change c * (x.1 / (1 + c * x.1)) < 1
  rw [← mul_div_assoc, div_lt_one h]; linarith

lemma tt_hh (hc : 0 ≤ c) {x : ℝ × ℝ} (hx : 0 < x.1) : tt c (hh c x) = x.1 := by
  have h := one_add_pos hc hx.le
  have h1 : 1 - c * (x.1 / (1 + c * x.1)) = 1 / (1 + c * x.1) := by field_simp; ring
  simp only [tt, hh]
  rw [h1]; field_simp

lemma MM_hh (hc : 0 ≤ c) {x : ℝ × ℝ} (hx : 0 < x.1) : MM c (hh c x) = x := by
  have h2 : 0 < 1 + x.1 := by linarith
  ext
  · exact tt_hh hc hx
  · have h3 := tt_hh hc hx
    have h4 : (hh c x).im = x.1 + 2 * π - x.1 / (1 + x.1) * (1 - x.2) := rfl
    simp only [MM]
    rw [h3, h4]
    field_simp; ring

lemma hh_MM {w : ℂ} (hw : w ∈ Om c) : hh c (MM c w) = w := by
  have h1 := tt_pos hw
  have h2 : 0 < 1 + tt c w := by linarith
  have h3 : 0 < 1 - c * w.re := by linarith [hw.2]
  apply Complex.ext
  · simp only [hh, MM]
    have : 1 + c * tt c w = 1 / (1 - c * w.re) := by rw [tt]; field_simp; ring
    rw [this, tt, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h3.ne']
  · simp only [hh, MM]; field_simp; ring

lemma MM_contOn : ContinuousOn (MM c) (Om c) := by
  have h1 : ContinuousOn (tt c) (Om c) :=
    continuous_re.continuousOn.div (by fun_prop) fun w hw => by linarith [hw.2]
  refine h1.prodMk (continuousOn_const.add (ContinuousOn.div ?_ h1 fun w hw => (tt_pos hw).ne'))
  exact ((continuous_im.continuousOn.sub h1).sub continuousOn_const).mul (continuousOn_const.add h1)

lemma hh_contOn (hc : 0 ≤ c) : ContinuousOn (hh c) {x | 0 ≤ x.1} := by
  have h1 : ContinuousOn (fun x : ℝ × ℝ => x.1 / (1 + c * x.1)) {x | 0 ≤ x.1} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (one_add_pos hc hx).ne'
  have h2 : ContinuousOn (fun x : ℝ × ℝ => x.1 / (1 + x.1)) {x | 0 ≤ x.1} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
      have : 0 ≤ x.1 := hx
      linarith
  have h3 : ContinuousOn (fun x : ℝ × ℝ =>
      (x.1 + 2 * π - x.1 / (1 + x.1) * (1 - x.2) : ℝ)) {x | 0 ≤ x.1} :=
    ContinuousOn.sub (by fun_prop) (h2.mul (by fun_prop))
  have h4 := (continuous_ofReal.comp_continuousOn h1).add
    ((continuous_ofReal.comp_continuousOn h3).mul (continuousOn_const (c := I)))
  refine h4.congr fun x _ => ?_
  exact (mk_eq_add_mul_I _ _)

lemma hC_ofReal (t δ : ℝ) : hC c t δ = hh c (t, δ) := by
  rw [hh, mk_eq_add_mul_I, hC]; push_cast; ring

lemma MM_add {w : ℂ} (hw : w ∈ Om c) : MM c (w + 2 * π * I) =
    ((MM c w).1, (MM c w).2 + 2 * π * (1 + (MM c w).1) / (MM c w).1) := by
  have h1 := tt_pos hw
  have h2 : tt c (w + 2 * π * I) = tt c w := by simp [tt]
  ext
  · exact h2
  · simp only [MM, h2]
    have : (w + 2 * π * I).im = w.im + 2 * π := by simp
    rw [this]; field_simp; ring

lemma add_mem_Om {w : ℂ} : w + 2 * π * I ∈ Om c ↔ w ∈ Om c := by simp [Om]

lemma one_lt_turn {t : ℝ} (ht : 0 < t) : 1 < 2 * π * (1 + t) / t := by
  rw [lt_div_iff₀ ht]
  nlinarith [Real.pi_gt_three]

section Sign

variable {t₀ δ₀ : ℝ}

private lemma tt_strict (hc : 0 ≤ c) (ht : 0 < t₀) :
    HasStrictFDerivAt (tt c) ((1 + c * t₀) ^ 2 • reCLM) (hh c (t₀, δ₀)) := by
  have h := one_add_pos hc ht.le
  have h1 : (1 : ℝ) - c * (t₀ / (1 + c * t₀)) = 1 / (1 + c * t₀) := by field_simp; ring
  have hne : (1 : ℝ) - c * (t₀ / (1 + c * t₀)) ≠ 0 := by rw [h1]; positivity
  have h2 : HasStrictDerivAt (fun x : ℝ => x / (1 - c * x)) ((1 + c * t₀) ^ 2)
      (reCLM (hh c (t₀, δ₀))) := by
    have h3 := (hasStrictDerivAt_id (t₀ / (1 + c * t₀))).fun_div
      (((hasStrictDerivAt_id (t₀ / (1 + c * t₀))).const_mul c).const_sub 1) hne
    refine h3.congr_deriv ?_
    simp only [id, h1]; field_simp; ring
  exact h2.comp_hasStrictFDerivAt _ reCLM.hasStrictFDerivAt

private lemma de_strict (hc : 0 ≤ c) (ht : 0 < t₀) :
    HasStrictFDerivAt (fun w => (MM c w).2)
      (((1 + t₀) / t₀) • imCLM + ((1 + c * t₀) ^ 2 * (((1 - δ₀) / (1 + t₀) ^ 2 - 1) *
        ((1 + t₀) / t₀))) • reCLM) (hh c (t₀, δ₀)) := by
  have h := one_add_pos hc ht.le
  have ht' : 0 < 1 + t₀ := by linarith
  have h1 := tt_strict (δ₀ := δ₀) hc ht
  have h0 : tt c (hh c (t₀, δ₀)) = t₀ := tt_hh hc ht
  have h2 : HasStrictDerivAt (fun x : ℝ => (1 + x) / x) (-1 / t₀ ^ 2) (tt c (hh c (t₀, δ₀))) := by
    rw [h0]
    have := ((hasStrictDerivAt_id t₀).const_add 1).fun_div (hasStrictDerivAt_id t₀) ht.ne'
    refine this.congr_deriv ?_
    simp only [id]; ring
  have h3 := h2.comp_hasStrictFDerivAt _ h1
  have h4 := ((imCLM.hasStrictFDerivAt (x := hh c (t₀, δ₀))).sub h1).sub_const (2 * π)
  have h5 := (h4.mul h3).const_add 1
  refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
  · simp only [MM, Function.comp_apply, imCLM_apply, Pi.mul_apply, Pi.sub_apply]; ring
  · have h6 : (hh c (t₀, δ₀)).im = t₀ + 2 * π - t₀ / (1 + t₀) * (1 - δ₀) := rfl
    ext w
    simp only [Function.comp_apply, imCLM_apply, add_apply, smul_apply, sub_apply, reCLM_apply,
      smul_eq_mul, Pi.sub_apply]
    rw [h0, h6]
    field_simp
    ring

/-- An affine path in the coordinates, continued to complex parameters. -/
noncomputable def chart (c t₀ δ₀ : ℝ) (d : ℝ × ℝ) (ξ : ℂ) : ℂ :=
  hC c (t₀ + ξ * d.1) (δ₀ + ξ * d.2)

lemma chart_ofReal (d : ℝ × ℝ) (x : ℝ) :
    chart c t₀ δ₀ d x = hh c (t₀ + x * d.1, δ₀ + x * d.2) := by
  rw [← hC_ofReal, chart]; push_cast; rfl

private lemma chart_diff (hc : 0 ≤ c) (ht : 0 < t₀) (d : ℝ × ℝ) :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), DifferentiableAt ℂ (chart c t₀ δ₀ d) ξ := by
  have h := one_add_pos hc ht.le
  have e1 : ∀ᶠ ξ in 𝓝 (0 : ℂ), 1 + (c : ℂ) * (t₀ + ξ * d.1) ≠ 0 := by
    have : ContinuousAt (fun ξ : ℂ => 1 + (c : ℂ) * (t₀ + ξ * d.1)) 0 := by fun_prop
    refine this.eventually_ne ?_
    simp only [zero_mul, add_zero]; exact_mod_cast h.ne'
  have e2 : ∀ᶠ ξ in 𝓝 (0 : ℂ), 1 + ((t₀ : ℂ) + ξ * d.1) ≠ 0 := by
    have : ContinuousAt (fun ξ : ℂ => 1 + ((t₀ : ℂ) + ξ * d.1)) 0 := by fun_prop
    refine this.eventually_ne ?_
    simp only [zero_mul, add_zero]; exact_mod_cast (by linarith : 1 + t₀ ≠ 0)
  filter_upwards [e1, e2] with ξ h1 h2
  have e3 : DifferentiableAt ℂ (fun ξ : ℂ => (t₀ + ξ * d.1) / (1 + c * (t₀ + ξ * d.1))) ξ :=
    DifferentiableAt.fun_div (by fun_prop) (by fun_prop) h1
  have e4 : DifferentiableAt ℂ (fun ξ : ℂ => (t₀ + ξ * d.1) / (1 + (t₀ + ξ * d.1))) ξ :=
    DifferentiableAt.fun_div (by fun_prop) (by fun_prop) h2
  unfold chart hC
  fun_prop

private lemma chart_strict (hc : 0 ≤ c) (ht : 0 < t₀) (d : ℝ × ℝ) :
    HasStrictDerivAt (chart c t₀ δ₀ d)
      (⟨d.1 / (1 + c * t₀) ^ 2, d.1 - d.1 / (1 + t₀) ^ 2 * (1 - δ₀) + t₀ / (1 + t₀) * d.2⟩ : ℂ)
      0 := by
  have h := one_add_pos hc ht.le
  have h1 : (1 : ℂ) + c * t₀ ≠ 0 := by exact_mod_cast h.ne'
  have h2 : (1 : ℂ) + t₀ ≠ 0 := by exact_mod_cast (by linarith : 1 + t₀ ≠ 0)
  have e1 : HasStrictDerivAt (fun ξ : ℂ => (t₀ : ℂ) + ξ * d.1) d.1 0 := by
    simpa using ((hasStrictDerivAt_id (0 : ℂ)).mul_const (d.1 : ℂ)).const_add (t₀ : ℂ)
  have e2 : HasStrictDerivAt (fun ξ : ℂ => (δ₀ : ℂ) + ξ * d.2) d.2 0 := by
    simpa using ((hasStrictDerivAt_id (0 : ℂ)).mul_const (d.2 : ℂ)).const_add (δ₀ : ℂ)
  have e3 := e1.fun_div ((e1.const_mul (c : ℂ)).const_add 1) (by simpa using h1)
  have e4 := e1.fun_div (e1.const_add 1) (by simpa using h2)
  have e5 := e3.add (((e1.add_const (2 * π : ℂ)).sub (e4.mul (e2.const_sub 1))).const_mul I)
  refine HasStrictDerivAt.congr_deriv (f := chart c t₀ δ₀ d) e5 ?_
  rw [mk_eq_add_mul_I]
  simp only [zero_mul, add_zero]
  push_cast
  field_simp
  ring

/-- The two sides of an analytic arc that is affine in the coordinates. -/
lemma chart_sign (hc : 0 ≤ c) (ht : 0 < t₀) {d : ℝ × ℝ} (hd : d ≠ 0) :
    ∀ᶠ ξ in 𝓝 (0 : ℂ),
      (0 < ξ.im → 0 < d.1 * ((MM c (chart c t₀ δ₀ d ξ)).2 - δ₀) -
        d.2 * ((MM c (chart c t₀ δ₀ d ξ)).1 - t₀)) ∧
      (ξ.im < 0 → d.1 * ((MM c (chart c t₀ δ₀ d ξ)).2 - δ₀) -
        d.2 * ((MM c (chart c t₀ δ₀ d ξ)).1 - t₀) < 0) := by
  have h := one_add_pos hc ht.le
  have ht' : 0 < 1 + t₀ := by linarith
  have h0 : chart c t₀ δ₀ d 0 = hh c (t₀, δ₀) := by
    have := chart_ofReal (c := c) (t₀ := t₀) (δ₀ := δ₀) d 0
    simpa using this
  have h1 := (chart_strict (δ₀ := δ₀) hc ht d).complexToReal_fderiv
  have h2 := (((de_strict (δ₀ := δ₀) hc ht).sub_const δ₀).const_mul d.1).sub
    (((tt_strict (δ₀ := δ₀) hc ht).sub_const t₀).const_mul d.2)
  rw [← h0] at h2
  have h3' := h2.comp (0 : ℂ) h1
  set ψ : ℂ → ℝ := (fun w => d.1 * ((MM c w).2 - δ₀) - d.2 * ((MM c w).1 - t₀)) ∘ chart c t₀ δ₀ d
  obtain ⟨L, hLe, h3⟩ : ∃ L : ℂ →L[ℝ] ℝ, L = _ ∧ HasStrictFDerivAt ψ L 0 := ⟨_, rfl, h3'⟩
  have hL : 0 < L I := by
    have e : L I = (1 + c * t₀) ^ 2 * ((1 + t₀) / t₀) *
        (d.1 * (1 - (1 - δ₀) / (1 + t₀) ^ 2) + t₀ / (1 + t₀) * d.2) ^ 2 +
        (1 + t₀) / t₀ * (d.1 ^ 2 / (1 + c * t₀) ^ 2) := by
      simp only [hLe, ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, reCLM_apply, imCLM_apply,
        smul_eq_mul, one_apply_eq_self, mul_re, mul_im, I_re, I_im]
      field_simp
      ring
    rw [e]
    by_cases hd1 : d.1 = 0
    · have hd2 : d.2 ≠ 0 := fun h => hd (Prod.ext hd1 h)
      rw [hd1]
      have : 0 < (0 * (1 - (1 - δ₀) / (1 + t₀) ^ 2) + t₀ / (1 + t₀) * d.2) ^ 2 := by
        rw [zero_mul, zero_add]; positivity
      have h5 := mul_pos (by positivity : 0 < (1 + c * t₀) ^ 2 * ((1 + t₀) / t₀)) this
      have h6 : (1 + t₀) / t₀ * ((0 : ℝ) ^ 2 / (1 + c * t₀) ^ 2) = 0 := by simp
      rw [h6, add_zero]; exact h5
    · have : 0 < (1 + t₀) / t₀ * (d.1 ^ 2 / (1 + c * t₀) ^ 2) := by positivity
      have h5 : 0 ≤ (1 + c * t₀) ^ 2 * ((1 + t₀) / t₀) *
        (d.1 * (1 - (1 - δ₀) / (1 + t₀) ^ 2) + t₀ / (1 + t₀) * d.2) ^ 2 := by positivity
      linarith
  have hreal : ∀ᶠ ξ in 𝓝 (0 : ℂ), ψ (ξ.re : ℂ) = 0 := by
    have : ContinuousAt (fun ξ : ℂ => t₀ + ξ.re * d.1) 0 := by fun_prop
    filter_upwards [this.eventually (lt_mem_nhds (by simpa using ht))] with ξ hξ
    simp only [ψ, Function.comp_apply]
    rw [chart_ofReal, MM_hh hc hξ]; ring
  have h4 := h3.isLittleO.def (half_pos hL)
  have h5 : Tendsto (fun ξ : ℂ => (ξ, (ξ.re : ℂ))) (𝓝 0) (𝓝 (0, 0)) := by
    have : Continuous fun ξ : ℂ => (ξ, (ξ.re : ℂ)) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h5.eventually h4, hreal] with ξ h6 h7
  have h8 : ξ - ξ.re = ξ.im • I := by
    apply Complex.ext <;> simp
  rw [h7, h8, map_smul, norm_smul, norm_I, mul_one, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    smul_eq_mul, abs_le] at h6
  change (0 < ξ.im → 0 < ψ ξ) ∧ (ξ.im < 0 → ψ ξ < 0)
  constructor <;> intro hi
  · rw [abs_of_pos hi] at h6
    nlinarith [mul_pos hL hi]
  · rw [abs_of_neg hi] at h6
    nlinarith [mul_pos hL (neg_pos.2 hi)]

lemma chart_nice (hc : 0 ≤ c) (ht : 0 < t₀) {d : ℝ × ℝ} (hd : d ≠ 0) :
    ∃ r > 0, DifferentiableOn ℂ (chart c t₀ δ₀ d) (ball 0 r) ∧
      InjOn (chart c t₀ δ₀ d) (ball 0 r) ∧
      ContinuousAt (chart c t₀ δ₀ d) 0 ∧ chart c t₀ δ₀ d 0 = hh c (t₀, δ₀) := by
  have h := one_add_pos hc ht.le
  have ht' : 0 < 1 + t₀ := by linarith
  have h1 := chart_strict (δ₀ := δ₀) hc ht d
  have hne : (⟨d.1 / (1 + c * t₀) ^ 2,
      d.1 - d.1 / (1 + t₀) ^ 2 * (1 - δ₀) + t₀ / (1 + t₀) * d.2⟩ : ℂ) ≠ 0 := by
    intro h0
    have e1 := congrArg re h0
    have e2 := congrArg im h0
    simp only [zero_re, zero_im] at e1 e2
    have e3 : d.1 = 0 := (div_eq_zero_iff.1 e1).resolve_right (by positivity)
    rw [e3] at e2
    have e4 : t₀ / (1 + t₀) * d.2 = 0 := by simpa using e2
    exact hd (Prod.ext e3 ((mul_eq_zero.1 e4).resolve_left (by positivity)))
  have h2 : ∃ s ∈ 𝓝 (0 : ℂ), InjOn (chart c t₀ δ₀ d) s :=
    ⟨_, ((h1.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph _).open_source.mem_nhds
      (h1.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source,
      ((h1.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph _).injOn⟩
  obtain ⟨s, hs, hs2⟩ := h2
  obtain ⟨r, hr, hr2⟩ := Metric.eventually_nhds_iff_ball.1
    ((chart_diff (δ₀ := δ₀) hc ht d).and hs)
  refine ⟨r, hr, fun z hz => (hr2 z hz).1.differentiableWithinAt, hs2.mono fun z hz => (hr2 z hz).2,
    h1.hasDerivAt.continuousAt, ?_⟩
  have := chart_ofReal (c := c) (t₀ := t₀) (δ₀ := δ₀) d 0
  simpa using this

end Sign

end ConstantinescuSewing
