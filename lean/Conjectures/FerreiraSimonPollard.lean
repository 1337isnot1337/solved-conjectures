import Conjectures.FerreiraSimonDiagonal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.ComplexMGF

-- `ext_of_mgf_eq_near_zero` is adapted from the private lemmas `lift_freq` and `local_mgf_ext`
-- in the Prove2Me submission b1834127-f32b-445f-a9e6-a8c300a23868 by @soup
-- (Prove2MeSimonStableInfimum.convex_order), Formalpedia export
-- 919d330fa98a790175cff0dde487f3b2602b875f. Apache-2.0. See lean/LICENSE-formalpedia.

/-!
# Pollard's formula and Ferreira–Simon's diagonal conjecture

For `0 < a < 1` and `x ≥ 0`, `E_a(-x^a)` is the Laplace transform at `x` of Pollard's density.
This proves the hypothesis `PollardRepresentation` of `FerreiraSimonDiagonal`, so
`a ↦ E_{a,a}(-1)` is strictly increasing on `(0, 1)`. Its limits at the endpoints of the
interval are `0` and `e⁻¹`.

The proof compares Laplace transforms in `x`. Cauchy's theorem on rectangles gives the
Stieltjes transform `s^(a-1) / (s^a + 1)` of the density, and termwise integration gives the
same value for the Laplace transform of the series when `s > 1`. A continuous function on the
positive half-line whose Laplace transform vanishes for every `s > 1` is zero.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory FerreiraSimonDiagonal

namespace FerreiraSimonPollard

/-! ### The Stieltjes transform of the density -/

private noncomputable def fermi (a : ℝ) (z : ℂ) : ℂ := (1 + Complex.exp (-(a * z)))⁻¹

private theorem fermi_denom_ne {a : ℝ} (ha : a ∈ Ioo 0 1) {z : ℂ} (hz : |z.im| < Real.pi / a) :
    1 + Complex.exp (-(a * z)) ≠ 0 := by
  intro h
  have him : (-(a * z) : ℂ).im = -(a * z.im) := by simp
  have hb : |a * z.im| < Real.pi := by
    rw [abs_mul, abs_of_pos ha.1, mul_comm]
    exact (lt_div_iff₀ ha.1).mp hz
  have hb' := abs_lt.mp hb
  have hl := Complex.log_exp (x := -(a * z)) (by rw [him]; linarith) (by rw [him]; linarith)
  rw [show Complex.exp (-(a * z)) = -1 by linear_combination h, Complex.log_neg_one] at hl
  have := congrArg Complex.im hl
  rw [him] at this
  simp at this
  linarith

/-- For `l = log s`, the quotient `(fermi a z - fermi a l) / (s - e^z)` with its removable
singularity at `l` filled in. Its jump between the lines `Im z = ±π` is a multiple of the
integrand of the Stieltjes transform. -/
private noncomputable def quotient (a l : ℝ) (z : ℂ) : ℂ :=
  dslope (fermi a) l z / -dslope Complex.exp l z

private theorem quotient_of_ne {a l : ℝ} {z : ℂ} (hz : z ≠ l) :
    quotient a l z = (fermi a z - fermi a l) / (Complex.exp l - Complex.exp z) := by
  have h := sub_ne_zero.mpr hz
  rw [quotient, dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_field, slope_def_field,
    ← neg_div, div_div_div_cancel_right₀ h, neg_sub]

private theorem quotient_differentiableOn {a : ℝ} (ha : a ∈ Ioo 0 1) (l : ℝ) :
    DifferentiableOn ℂ (quotient a l) {z | |z.im| ≤ Real.pi} := by
  have hpi : Real.pi < Real.pi / a := (lt_div_iff₀ ha.1).mpr (by nlinarith [ha.2, Real.pi_pos])
  let U : Set ℂ := {z | |z.im| < Real.pi / a}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hl : U ∈ 𝓝 (l : ℂ) := hU.mem_nhds (by simpa [U] using Real.pi_pos.trans hpi)
  have hf : DifferentiableOn ℂ (fermi a) U := by
    intro z hz
    unfold fermi
    have hd : DifferentiableAt ℂ (fun z : ℂ => 1 + Complex.exp (-(a * z))) z := by fun_prop
    exact (hd.inv (fermi_denom_ne ha hz)).differentiableWithinAt
  have h₁ := (Complex.differentiableOn_dslope hl).mpr hf
  have h₂ := (Complex.differentiableOn_dslope (s := univ) (c := (l : ℂ)) univ_mem).mpr
    Complex.differentiable_exp.differentiableOn
  refine (h₁.mono fun z hz => lt_of_le_of_lt hz hpi).div (h₂.mono (subset_univ _)).neg ?_
  intro z hz
  apply neg_ne_zero.mpr
  rcases eq_or_ne z l with rfl | hne
  · rw [dslope_same, Complex.deriv_exp]
    exact Complex.exp_ne_zero _
  · rw [dslope_of_ne _ hne, slope_def_field]
    refine div_ne_zero (sub_ne_zero.mpr fun h => ?_) (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have him : z.im = n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
    have hz' : |z.im| ≤ Real.pi := hz
    rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at hz'
    have hn1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hn1)
    exact hne (by simpa [hn0] using hn)

private theorem tendsto_fermi_exponent {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℂ => -(a * z)) (comap Complex.re atTop) (comap Complex.re atBot) ∧
    Tendsto (fun z : ℂ => -(a * z)) (comap Complex.re atBot) (comap Complex.re atTop) := by
  constructor <;> rw [tendsto_comap_iff]
  · have h : Complex.re ∘ (fun z : ℂ => -(a * z)) = fun z => -(a * z.re) := by ext z; simp
    rw [h]
    exact tendsto_neg_atTop_atBot.comp (tendsto_comap.const_mul_atTop ha)
  · have h : Complex.re ∘ (fun z : ℂ => -(a * z)) = fun z => -(a * z.re) := by ext z; simp
    rw [h]
    exact tendsto_neg_atBot_atTop.comp (tendsto_comap.const_mul_atBot ha)

private theorem quotient_tendsto_right {a : ℝ} (ha : 0 < a) (l : ℝ) :
    Tendsto (quotient a l) (comap Complex.re atTop) (𝓝 0) := by
  have hf : Tendsto (fermi a) (comap Complex.re atTop) (𝓝 1) := by
    change Tendsto (fun z => (1 + Complex.exp (-(a * z)))⁻¹) _ _
    simpa using ((Complex.tendsto_exp_comap_re_atBot.comp
      (tendsto_fermi_exponent ha).1).const_add 1).inv₀ (by simp)
  have hd : Tendsto (fun z : ℂ => (Complex.exp l - Complex.exp z)⁻¹)
      (comap Complex.re atTop) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp
      ((tendsto_const_sub_cobounded _).comp Complex.tendsto_exp_comap_re_atTop)
  have h := (hf.sub_const (fermi a l)).mul hd
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop l)] with z hz
  rw [quotient_of_ne (fun h => by simp [h] at hz), div_eq_mul_inv]

private theorem quotient_tendsto_left {a : ℝ} (ha : 0 < a) (l : ℝ) :
    Tendsto (quotient a l) (comap Complex.re atBot) (𝓝 (-fermi a l / Complex.exp l)) := by
  have hf : Tendsto (fermi a) (comap Complex.re atBot) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_const_add_cobounded _).comp
      (Complex.tendsto_exp_comap_re_atTop.comp (tendsto_fermi_exponent ha).2))
  have h := (hf.sub_const (fermi a l)).div
    (Complex.tendsto_exp_comap_re_atBot.const_sub (Complex.exp l))
    (by simp)
  rw [zero_sub, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_lt_atBot l)] with z hz
  rw [quotient_of_ne (fun h => by simp [h] at hz)]
  rfl

/-- Integrals over the segments `Re z = x`, `|Im z| ≤ π` converge when the function has a limit
along `Re z`, uniformly in `Im z`. -/
private theorem tendsto_vertical {F : ℂ → ℂ} {L : ℂ} {f : Filter ℝ} [f.IsCountablyGenerated]
    (hc : ContinuousOn F {z | |z.im| ≤ Real.pi}) (h : Tendsto F (comap Complex.re f) (𝓝 L)) :
    Tendsto (fun x : ℝ => ∫ y : ℝ in -Real.pi..Real.pi, F (x + y * Complex.I)) f
      (𝓝 (2 * Real.pi * L)) := by
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hlim : 2 * Real.pi * L = ∫ _ : ℝ in -Real.pi..Real.pi, L := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  have hev : ∀ᶠ x : ℝ in f, ∀ y : ℝ, ‖F (x + y * Complex.I)‖ ≤ ‖L‖ + 1 := by
    have := h.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))
    filter_upwards [eventually_comap.mp this] with x hx y
    exact (hx _ (by simp)).le
  rw [hlim]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖L‖ + 1)
    (Eventually.of_forall fun x => ?_) (hev.mono fun x hx => ae_of_all _ fun y _ => hx y)
    (by simp) (ae_of_all _ fun y _ => h.comp (tendsto_comap_iff.mpr ?_))
  · refine ContinuousOn.aestronglyMeasurable (hc.comp (by fun_prop) fun y hy => ?_)
      measurableSet_uIoc
    rw [uIoc_of_le hp] at hy
    simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩
  · refine tendsto_id.congr fun x => ?_
    simp

private theorem density_eq (a r : ℝ) :
    density a r = (Real.sin (Real.pi * a) / Real.pi) * r ^ (a - 1) /
      ((r ^ a) ^ 2 + 2 * Real.cos (Real.pi * a) * r ^ a + 1) := rfl

private theorem quotient_jump {a : ℝ} (ha : a ∈ Ioo 0 1) (l x : ℝ) :
    quotient a l (x + (-Real.pi : ℝ) * Complex.I) - quotient a l (x + Real.pi * Complex.I) =
      -(2 * Real.pi * Complex.I) *
        ((Real.exp x * (density a (Real.exp x) * (Real.exp l + Real.exp x)⁻¹) : ℝ) : ℂ) := by
  have hne (t : ℝ) (ht : t ≠ 0) : (x + t * Complex.I : ℂ) ≠ l := fun h =>
    ht (by simpa using congrArg Complex.im h)
  have hsin : 0 < Real.sin (Real.pi * a) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos ha.1) (by nlinarith [ha.2, Real.pi_pos])
  rw [quotient_of_ne (hne _ (neg_ne_zero.mpr Real.pi_ne_zero)),
    quotient_of_ne (hne _ Real.pi_ne_zero)]
  have he₁ : Complex.exp (x + (-Real.pi : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have he₂ : Complex.exp (x + Real.pi * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [he₁, he₂, ← sub_div]
  set y := Real.exp (a * x) with hy
  have hy0 : 0 < y := Real.exp_pos _
  set c := Real.cos (Real.pi * a) with hc
  set σ := Real.sin (Real.pi * a) with hσ
  have hcs : c ^ 2 + σ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have hcsC : (c : ℂ) ^ 2 + (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hplus : (y : ℂ) + c + σ * Complex.I ≠ 0 := fun h =>
    hsin.ne' (by simpa using congrArg Complex.im h)
  have hminus : (y : ℂ) + c - σ * Complex.I ≠ 0 := fun h =>
    hsin.ne' (by simpa using congrArg Complex.im h)
  have hf₁ : fermi a (x + (-Real.pi : ℝ) * Complex.I) = y / (y + c + σ * Complex.I) := by
    have : Complex.exp (-(a * (x + (-Real.pi : ℝ) * Complex.I))) =
        (y : ℂ)⁻¹ * (c + σ * Complex.I) := by
      rw [hy, hc, hσ, Complex.ofReal_exp, ← Complex.exp_neg, Complex.ofReal_cos,
        Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [fermi, this, eq_div_iff hplus, inv_mul_eq_iff_eq_mul₀ ?_]
    · field_simp
      ring
    · rw [show 1 + (y : ℂ)⁻¹ * (c + σ * Complex.I) = (y : ℂ)⁻¹ * (y + c + σ * Complex.I) by
        field_simp
        ring]
      exact mul_ne_zero (inv_ne_zero hyC) hplus
  have hf₂ : fermi a (x + Real.pi * Complex.I) = y / (y + c - σ * Complex.I) := by
    have : Complex.exp (-(a * (x + Real.pi * Complex.I))) =
        (y : ℂ)⁻¹ * (c - σ * Complex.I) := by
      rw [hy, hc, hσ, Complex.ofReal_exp, ← Complex.exp_neg, Complex.ofReal_cos,
        Complex.ofReal_sin, sub_eq_add_neg, ← neg_mul (Complex.sin _), ← Complex.cos_neg,
        ← Complex.sin_neg, ← Complex.exp_mul_I, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [fermi, this, eq_div_iff hminus, inv_mul_eq_iff_eq_mul₀ ?_]
    · field_simp
      ring
    · rw [show 1 + (y : ℂ)⁻¹ * (c - σ * Complex.I) = (y : ℂ)⁻¹ * (y + c - σ * Complex.I) by
        field_simp
        ring]
      exact mul_ne_zero (inv_ne_zero hyC) hminus
  have hD : 0 < y ^ 2 + 2 * c * y + 1 := by nlinarith [sq_nonneg (y + c), sq_pos_of_pos hsin]
  have hDC : (y : ℂ) ^ 2 + 2 * c * y + 1 ≠ 0 := by exact_mod_cast hD.ne'
  have hE : (Real.exp l : ℂ) + Real.exp x ≠ 0 := by
    exact_mod_cast (add_pos (Real.exp_pos l) (Real.exp_pos x)).ne'
  have hden : Real.exp x * density a (Real.exp x) =
      σ / Real.pi * y / (y ^ 2 + 2 * c * y + 1) := by
    have h₁ : Real.exp x ^ a = y := by rw [← Real.exp_mul, mul_comm]
    have h₂ : Real.exp x * Real.exp x ^ (a - 1) = y := by
      rw [Real.rpow_sub_one (Real.exp_pos x).ne', h₁]
      field_simp
    rw [density_eq, h₁]
    calc
      _ = σ / Real.pi * (Real.exp x * Real.exp x ^ (a - 1)) / (y ^ 2 + 2 * c * y + 1) := by ring
      _ = _ := by rw [h₂]
  have hprod : ((y : ℂ) + c + σ * Complex.I) * (y + c - σ * Complex.I) =
      y ^ 2 + 2 * c * y + 1 := by
    linear_combination hcsC - (σ : ℂ) ^ 2 * Complex.I_sq
  have hsub : (y : ℂ) / (y + c + σ * Complex.I) - y / (y + c - σ * Complex.I) =
      -(2 * Complex.I * σ * y) / (y ^ 2 + 2 * c * y + 1) := by
    rw [div_sub_div _ _ hplus hminus, hprod]
    congr 1
    ring
  rw [← mul_assoc, hden, hf₁, hf₂, sub_sub_sub_cancel_right, hsub, ← Complex.ofReal_exp l,
    sub_neg_eq_add]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp]
  field_simp

/-- The total mass of Pollard's density is one. -/
theorem integral_density {a : ℝ} (ha : a ∈ Ioo 0 1) : ∫ r in Ioi 0, density a r = 1 := by
  simpa using integral_density_eq_quantile ha fun _ => 1

private theorem integrable_density_exp {a s : ℝ} (ha : a ∈ Ioo 0 1) (hs : 0 < s) :
    Integrable fun x : ℝ => Real.exp x * (density a (Real.exp x) * (s + Real.exp x)⁻¹) := by
  have h : Integrable fun x : ℝ => Real.exp x * density a (Real.exp x) := by
    refine .of_integral_ne_zero ?_
    have := integral_comp_exp (density a)
    simp only [smul_eq_mul] at this
    rw [this, integral_density ha]
    exact one_ne_zero
  simp_rw [← mul_assoc]
  refine h.mul_bdd (c := s⁻¹) (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_inv, Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hs (by linarith [Real.exp_pos x])

/-- The Stieltjes transform of Pollard's density, for every `s > 0`. -/
theorem integral_density_mul_inv {a s : ℝ} (ha : a ∈ Ioo 0 1) (hs : 0 < s) :
    ∫ r in Ioi 0, density a r * (s + r)⁻¹ = s ^ (a - 1) / (s ^ a + 1) := by
  let l := Real.log s
  have hl : Real.exp l = s := Real.exp_log hs
  let g := fun x : ℝ => Real.exp x * (density a (Real.exp x) * (Real.exp l + Real.exp x)⁻¹)
  have hg : Integrable g := by simpa only [g, hl] using integrable_density_exp ha hs
  have hd := quotient_differentiableOn ha l
  have hpi := Real.pi_pos
  have hrow (t : ℝ) (ht : |t| ≤ Real.pi) :
      Continuous fun x : ℝ => quotient a l (x + t * Complex.I) :=
    hd.continuousOn.comp_continuous (by fun_prop) fun x => by simpa using ht
  have hrect (R : ℝ) :
      -(2 * Real.pi * Complex.I) * ((∫ x in -R..R, g x : ℝ) : ℂ) +
        Complex.I * (∫ y : ℝ in -Real.pi..Real.pi, quotient a l (R + y * Complex.I)) -
        Complex.I * (∫ y : ℝ in -Real.pi..Real.pi,
          quotient a l ((-R : ℝ) + y * Complex.I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (quotient a l)
      ⟨-R, -Real.pi⟩ ⟨R, Real.pi⟩ (hd.mono fun z hz => by
        have := hz.2
        rw [mem_preimage, uIcc_of_le (by linarith)] at this
        exact abs_le.mpr this)
    simp only [smul_eq_mul] at h
    rw [← intervalIntegral.integral_sub
      ((hrow _ (by rw [abs_neg, abs_of_pos hpi])).intervalIntegrable ..)
      ((hrow _ (abs_of_pos hpi).le).intervalIntegrable ..)] at h
    simp_rw [quotient_jump ha l] at h
    rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at h
  have hlim₁ : Tendsto (fun R : ℝ => ((∫ x in -R..R, g x : ℝ) : ℂ)) atTop
      (𝓝 ((∫ x, g x : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id)
  have hlim₂ := tendsto_vertical hd.continuousOn (quotient_tendsto_right ha.1 l)
  have hlim₃ := (tendsto_vertical hd.continuousOn (quotient_tendsto_left ha.1 l)).comp
    tendsto_neg_atTop_atBot
  have hlim := ((hlim₁.const_mul (-(2 * Real.pi * Complex.I))).add
    (hlim₂.const_mul Complex.I)).sub (hlim₃.const_mul Complex.I)
  have hz := tendsto_nhds_unique (hlim.congr hrect) tendsto_const_nhds
  have hsa : 0 < s ^ a := Real.rpow_pos_of_pos hs a
  have hfl : fermi a l = ((1 + (s ^ a)⁻¹)⁻¹ : ℝ) := by
    have : Complex.exp (-(a * l)) = (((s ^ a)⁻¹ : ℝ) : ℂ) := by
      rw [← Real.rpow_neg hs.le, Real.rpow_def_of_pos hs, Complex.ofReal_exp]
      push_cast
      congr 1
      ring
    rw [fermi, this]
    push_cast
    rfl
  have hval : ((∫ x, g x : ℝ) : ℂ) = (((1 + (s ^ a)⁻¹)⁻¹ / s : ℝ) : ℂ) := by
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    rw [hfl, ← Complex.ofReal_exp, hl] at hz
    apply mul_left_cancel₀ h2
    push_cast at hz ⊢
    linear_combination -hz
  have hcv := integral_comp_exp fun r => density a r * (s + r)⁻¹
  simp only [smul_eq_mul] at hcv
  rw [← hcv]
  have hval' := Complex.ofReal_injective hval
  simp only [g, hl] at hval'
  rw [hval', Real.rpow_sub_one hs.ne']
  field_simp

/-! ### The Laplace transform of the density integral -/

/-- The Laplace transform of Pollard's density. -/
noncomputable def densityLaplace (a x : ℝ) : ℝ :=
  ∫ r in Ioi 0, Real.exp (-(x * r)) * density a r

private theorem densityLaplace_eq {a : ℝ} (ha : a ∈ Ioo 0 1) (x : ℝ) :
    densityLaplace a x = ∫ u in Ioo 0 1, Real.exp (-(x * Real.exp (logQuantile a u))) := by
  rw [densityLaplace, ← integral_density_eq_quantile ha fun r => Real.exp (-(x * r))]
  simp_rw [mul_comm]

private theorem measurable_logQuantile (a : ℝ) : Measurable (logQuantile a) := by
  unfold logQuantile
  fun_prop

private theorem densityLaplace_continuousOn {a : ℝ} (ha : a ∈ Ioo 0 1) :
    ContinuousOn (densityLaplace a) (Ici 0) := by
  have hm := measurable_logQuantile a
  rw [funext (densityLaplace_eq ha)]
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun x _ => ?_)
    (fun x hx => ae_of_all _ fun u => ?_) (by simp) (ae_of_all _ fun u => by fun_prop)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · have hx' : 0 ≤ x := hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem laplace_densityLaplace {a s : ℝ} (ha : a ∈ Ioo 0 1) (hs : 0 < s) :
    ∫ x in Ioi 0, Real.exp (-(s * x)) * densityLaplace a x = s ^ (a - 1) / (s ^ a + 1) := by
  have hm := measurable_logQuantile a
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-(s * x))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0
  have hprod : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(s * p.1)) * Real.exp (-(p.1 * Real.exp (logQuantile a p.2))))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) := by simp
    refine (hexp.mul_prod h1).mono (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    have hpos : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))),
        p.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos] with p hp
    have hp' : 0 < p.1 := hp
    simp only [norm_mul, norm_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  simp_rw [densityLaplace_eq ha, ← integral_const_mul]
  rw [integral_integral_swap hprod, ← integral_density_mul_inv ha hs,
    integral_density_eq_quantile ha]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hc : -(s + Real.exp (logQuantile a u)) < 0 := by
    linarith [Real.exp_pos (logQuantile a u)]
  have h := integral_exp_mul_Ioi hc 0
  simp only [mul_zero, Real.exp_zero] at h
  simp only [← Real.exp_add]
  rw [show (fun x : ℝ => Real.exp (-(s * x) + -(x * Real.exp (logQuantile a u)))) =
    fun x => Real.exp (-(s + Real.exp (logQuantile a u)) * x) by ext x; congr 1; ring, h,
    neg_div_neg_eq, one_div]

/-! ### The Laplace transform of the series -/

private theorem gamma_lower_bound {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    Real.exp (-(R + 1)) * R ^ t ≤ Real.Gamma (t + 1) := by
  rw [Real.Gamma_eq_integral (show 0 < t + 1 by linarith), add_sub_cancel_right]
  have hgi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ t) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (show 0 < t + 1 by linarith)
  have hsub : Ioc R (R + 1) ⊆ Ioi 0 := fun x hx => hR.trans hx.1
  calc
    _ = ∫ _ in Ioc R (R + 1), Real.exp (-(R + 1)) * R ^ t := by simp
    _ ≤ ∫ x in Ioc R (R + 1), Real.exp (-x) * x ^ t := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) (hgi.mono_set hsub) measurableSet_Ioc
      intro x hx
      exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hx.2))
        (Real.rpow_le_rpow hR.le hx.1.le ht) (Real.rpow_nonneg hR.le _) (Real.exp_pos _).le
    _ ≤ _ := by
      apply setIntegral_mono_set hgi _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)

/-- The one-parameter Mittag–Leffler series is continuous on the real line. -/
theorem continuous_mittagLeffler_one {a : ℝ} (ha : 0 < a) : Continuous (mittagLeffler a 1) := by
  rw [continuous_iff_continuousAt]
  intro z
  let M := |z| + 1
  have hM : 0 < M := by positivity
  let R := (2 * M) ^ a⁻¹
  have hR : 0 < R := by positivity
  have hRa : R ^ a = 2 * M := Real.rpow_inv_rpow (by positivity) ha.ne'
  have hc : ContinuousOn (mittagLeffler a 1) (Icc (-M) M) := by
    refine continuousOn_tsum (u := fun n : ℕ => Real.exp (R + 1) * (1 / 2 : ℝ) ^ n)
      (fun n => by fun_prop) (summable_geometric_two.mul_left _) fun n x hx => ?_
    have hG := gamma_lower_bound hR (mul_nonneg ha.le (Nat.cast_nonneg n))
    rw [Real.rpow_mul hR.le, hRa, Real.rpow_natCast] at hG
    have hG0 : 0 < Real.Gamma (a * n + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hG0.le, div_le_iff₀ hG0]
    calc
      |x| ^ n ≤ M ^ n := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) n
      _ = Real.exp (R + 1) * (1 / 2) ^ n * (Real.exp (-(R + 1)) * (2 * M) ^ n) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← mul_pow]
        congr 1
        ring
      _ ≤ _ := by gcongr
  exact hc.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le z]) (by linarith [le_abs_self z]))

private theorem laplace_mittagLeffler {a s : ℝ} (ha : 0 < a) (hs : 1 < s) :
    ∫ x in Ioi 0, Real.exp (-(s * x)) * mittagLeffler a 1 (-(x ^ a)) =
      s ^ (a - 1) / (s ^ a + 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  let G := fun (n : ℕ) (x : ℝ) => x ^ (a * n + 1 - 1) * Real.exp (-(s * x))
  let F := fun (n : ℕ) (x : ℝ) => (-1) ^ n / Real.Gamma (a * n + 1) * G n x
  have hG (n : ℕ) : 0 < Real.Gamma (a * n + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hI (n : ℕ) : ∫ x in Ioi 0, G n x = (1 / s) ^ (a * n + 1) * Real.Gamma (a * n + 1) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hs0
  have hGi (n : ℕ) : IntegrableOn (G n) (Ioi 0) :=
    .of_integral_ne_zero (by rw [hI]; have := hG n; positivity)
  have hq : (1 / s) ^ a < 1 := Real.rpow_lt_one (by positivity) ((div_lt_one hs0).mpr hs) ha
  have hq0 : 0 < (1 / s) ^ a := by positivity
  have hpow (n : ℕ) : (1 / s) ^ (a * n + 1) = 1 / s * ((1 / s) ^ a) ^ n := by
    rw [Real.rpow_add_one (by positivity), Real.rpow_mul (by positivity), Real.rpow_natCast,
      mul_comm]
  have hnorm (n : ℕ) : ∫ x in Ioi 0, ‖F n x‖ = 1 / s * ((1 / s) ^ a) ^ n := by
    rw [← hpow]
    calc
      _ = ∫ x in Ioi 0, (Real.Gamma (a * n + 1))⁻¹ * G n x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx' : 0 < x := hx
        have : 0 ≤ G n x := by positivity
        simp [F, abs_of_pos (hG n), abs_of_nonneg this]
      _ = _ := by
        rw [integral_const_mul, hI]
        field_simp [(hG n).ne']
  have hint (n : ℕ) : ∫ x in Ioi 0, F n x = 1 / s * (-(1 / s) ^ a) ^ n := by
    rw [integral_const_mul, hI, hpow, neg_pow ((1 / s) ^ a)]
    field_simp [(hG n).ne']
  have hsum := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi 0))
    (F := F) (fun n => (hGi n).const_mul _) (by
      simp_rw [hnorm]
      exact (summable_geometric_of_lt_one hq0.le hq).mul_left _)
  simp_rw [hint] at hsum
  have hgeo := (hasSum_geometric_of_abs_lt_one (r := -(1 / s) ^ a)
    (by rwa [abs_neg, abs_of_pos hq0])).mul_left (1 / s)
  calc
    _ = ∫ x in Ioi 0, ∑' n, F n x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : 0 < x := hx
      simp only [mittagLeffler]
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [F, G, add_sub_cancel_right]
      rw [neg_pow, Real.rpow_mul hx'.le, Real.rpow_natCast]
      ring
    _ = 1 / s * (1 - -(1 / s) ^ a)⁻¹ := hsum.unique hgeo
    _ = _ := by
      have hsa : 0 < s ^ a := Real.rpow_pos_of_pos hs0 a
      rw [Real.rpow_sub_one hs0.ne', Real.div_rpow zero_le_one hs0.le, Real.one_rpow,
        sub_neg_eq_add]
      field_simp

/-! ### Uniqueness -/

/-- Finite measures on the line are equal when their moment generating functions agree and are
finite on `(-1, 1)`. -/
private theorem ext_of_mgf_eq_near_zero {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t ∈ Ioo (-1 : ℝ) 1, Integrable (fun x => Real.exp (t * x)) μ)
    (hν : ∀ t ∈ Ioo (-1 : ℝ) 1, Integrable (fun x => Real.exp (t * x)) ν)
    (h : ∀ t ∈ Ioo (-1 : ℝ) 1, mgf id μ t = mgf id ν t) : μ = ν := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have ha (ρ : Measure ℝ) (hρ : ∀ t ∈ Ioo (-1 : ℝ) 1, Integrable (fun x => Real.exp (t * x)) ρ) :
      AnalyticOnNhd ℂ (complexMGF id ρ) (Complex.reLm ⁻¹' Ioo (-1) 1) := fun z hz =>
    analyticAt_complexMGF (interior_maximal (fun t ht => hρ t ht) isOpen_Ioo hz)
  have he : EqOn (complexMGF id μ) (complexMGF id ν) (Complex.reLm ⁻¹' Ioo (-1) 1) := by
    refine (ha μ hμ).eqOn_of_preconnected_of_frequently_eq (ha ν hν)
      ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected
      (z₀ := ((0 : ℝ) : ℂ)) h0 ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] ((0 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt,
          eventually_mem_nhdsWithin.mono fun x hx => Complex.ofReal_injective.ne hx⟩
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0)] with t ht
    rw [complexMGF_ofReal, complexMGF_ofReal, h t ht]
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  apply he
  change ((t : ℂ) * Complex.I).re ∈ Ioo (-1 : ℝ) 1
  simp

/-- A continuous function on the positive half-line is zero if its Laplace transform converges
absolutely and vanishes at every `s > 1`. -/
theorem eq_zero_of_laplace_eq_zero {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0))
    (hi : ∀ s, 1 < s → IntegrableOn (fun x => Real.exp (-(s * x)) * h x) (Ioi 0))
    (hz : ∀ s, 1 < s → ∫ x in Ioi 0, Real.exp (-(s * x)) * h x = 0) :
    ∀ x ∈ Ioi 0, h x = 0 := by
  let m := volume.restrict (Ioi (0 : ℝ))
  let w := fun (k : ℝ → ℝ) (x : ℝ) => Real.exp (-(2 * x)) * max (k x) 0
  have hw0 (k : ℝ → ℝ) (x : ℝ) : 0 ≤ w k x := by positivity
  have hwm (k : ℝ → ℝ) (hk : ContinuousOn k (Ioi 0)) : AEMeasurable (w k) m :=
    ContinuousOn.aemeasurable (by fun_prop) measurableSet_Ioi
  have hwi (k : ℝ → ℝ)
      (hki : ∀ s, 1 < s → IntegrableOn (fun x => Real.exp (-(s * x)) * k x) (Ioi 0))
      (t : ℝ) (ht : t < 1) : Integrable (fun x => w k x * Real.exp (t * x)) m := by
    refine (hki (2 - t) (by linarith)).pos_part.congr (ae_of_all _ fun x => ?_)
    simp only [w]
    rw [mul_right_comm, ← Real.exp_add, mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
    ring_nf
  let ρ := fun k : ℝ → ℝ => m.withDensity fun x => ENNReal.ofReal (w k x)
  have hint (k : ℝ → ℝ) (hk : ContinuousOn k (Ioi 0)) (t : ℝ) :
      ∫ x, Real.exp (t * x) ∂(ρ k) = ∫ x, w k x * Real.exp (t * x) ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hwm k hk).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw0 k _), smul_eq_mul]
  have hinteg (k : ℝ → ℝ) (hk : ContinuousOn k (Ioi 0))
      (hki : ∀ s, 1 < s → IntegrableOn (fun x => Real.exp (-(s * x)) * k x) (Ioi 0))
      (t : ℝ) (ht : t < 1) : Integrable (fun x => Real.exp (t * x)) (ρ k) := by
    rw [integrable_withDensity_iff_integrable_smul₀' (hwm k hk).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hw0 k _), smul_eq_mul] using hwi k hki t ht
  have hfin (k : ℝ → ℝ) (hk : ContinuousOn k (Ioi 0))
      (hki : ∀ s, 1 < s → IntegrableOn (fun x => Real.exp (-(s * x)) * k x) (Ioi 0)) :
      IsFiniteMeasure (ρ k) := by
    have := hinteg k hk hki 0 one_pos
    simpa [integrable_const_iff] using this
  have hcn : ContinuousOn (fun x => -h x) (Ioi 0) := hc.neg
  have hin (s : ℝ) (hs : 1 < s) :
      IntegrableOn (fun x => Real.exp (-(s * x)) * -h x) (Ioi 0) := by
    simp only [mul_neg]
    exact (hi s hs).neg
  have := hfin h hc hi
  have := hfin _ hcn hin
  have heq : ρ h = ρ fun x => -h x := by
    refine ext_of_mgf_eq_near_zero (fun t ht => hinteg h hc hi t ht.2)
      (fun t ht => hinteg _ hcn hin t ht.2) fun t ht => ?_
    simp only [mgf, id_eq]
    rw [hint h hc, hint _ hcn, ← sub_eq_zero,
      ← integral_sub (hwi h hi t ht.2) (hwi _ hin t ht.2), ← hz (2 - t) (by linarith [ht.2])]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hexp : Real.exp (-((2 - t) * x)) = Real.exp (-(2 * x)) * Real.exp (t * x) := by
      rw [← Real.exp_add]
      ring_nf
    have hpart : max (h x) 0 - max (-h x) 0 = h x := by
      rcases le_total 0 (h x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hx, max_eq_left (by linarith)]
        ring
    simp only [w]
    rw [hexp]
    linear_combination Real.exp (-(2 * x)) * Real.exp (t * x) * hpart
  have hae := (withDensity_eq_iff_of_sigmaFinite (hwm h hc).ennreal_ofReal
    (hwm _ hcn).ennreal_ofReal).mp heq
  refine Measure.eqOn_open_of_ae_eq (hae.mono fun x hx => ?_) isOpen_Ioi hc continuousOn_const
  have hx' := (ENNReal.ofReal_eq_ofReal_iff (hw0 h x) (hw0 (fun x => -h x) x)).mp hx
  have hx'' := mul_left_cancel₀ (Real.exp_pos (-(2 * x))).ne' hx'
  rcases le_total 0 (h x) with h0 | h0
  · rwa [max_eq_left h0, max_eq_right (by linarith)] at hx''
  · rw [max_eq_right h0, max_eq_left (by linarith)] at hx''
    simpa using hx''.symm

/-! ### Pollard's formula and the conjecture -/

/-- Pollard's formula: for `0 < a < 1` and every `x ≥ 0`, the value `E_a(-x^a)` is the Laplace
transform of Pollard's density. -/
theorem pollard_formula {a x : ℝ} (ha : a ∈ Ioo 0 1) (hx : 0 ≤ x) :
    mittagLeffler a 1 (-(x ^ a)) = ∫ r in Ioi 0, Real.exp (-(x * r)) * density a r := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow ha.1.ne', neg_zero, mittagLeffler, tsum_eq_single 0]
    · simp [integral_density ha]
    · intro n hn
      simp [hn]
  · have hne (s : ℝ) (hs : 1 < s) : s ^ (a - 1) / (s ^ a + 1) ≠ 0 := by
      have : 0 < s := zero_lt_one.trans hs
      positivity
    have h₁ (s : ℝ) (hs : 1 < s) :
        IntegrableOn (fun x => Real.exp (-(s * x)) * mittagLeffler a 1 (-(x ^ a))) (Ioi 0) :=
      .of_integral_ne_zero (by rw [laplace_mittagLeffler ha.1 hs]; exact hne s hs)
    have h₂ (s : ℝ) (hs : 1 < s) :
        IntegrableOn (fun x => Real.exp (-(s * x)) * densityLaplace a x) (Ioi 0) :=
      .of_integral_ne_zero (by
        rw [laplace_densityLaplace ha (zero_lt_one.trans hs)]; exact hne s hs)
    have hcont : ContinuousOn (fun x : ℝ => mittagLeffler a 1 (-(x ^ a))) (Ioi 0) :=
      ((continuous_mittagLeffler_one ha.1).comp
        (Real.continuous_rpow_const ha.1.le).neg).continuousOn
    refine sub_eq_zero.mp (eq_zero_of_laplace_eq_zero
      (h := fun x => mittagLeffler a 1 (-(x ^ a)) - densityLaplace a x)
      (hcont.sub ((densityLaplace_continuousOn ha).mono Ioi_subset_Ici_self)) ?_ ?_ x hx)
    · intro s hs
      simp only [mul_sub]
      exact (h₁ s hs).sub (h₂ s hs)
    · intro s hs
      simp only [mul_sub]
      rw [integral_sub (h₁ s hs) (h₂ s hs), laplace_mittagLeffler ha.1 hs,
        laplace_densityLaplace ha (zero_lt_one.trans hs), sub_self]

/-- The hypothesis of `FerreiraSimonDiagonal.diagonal_strictMono_of_pollard` holds. -/
theorem pollardRepresentation : PollardRepresentation := by
  intro a ha
  filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with x hx
  rw [pollard_formula ha hx.le]
  simp_rw [mul_comm (density a _), neg_mul]

/-- Remark 5(b) of Ferreira and Simon: `a ↦ E_{a,a}(-1)` is strictly increasing on `(0, 1)`. -/
theorem diagonal_strictMono : StrictMonoOn (fun a => mittagLeffler a a (-1)) (Ioo 0 1) :=
  diagonal_strictMono_of_pollard pollardRepresentation

/-- The diagonal Mittag–Leffler value `E_{a,a}(-1)`, written as in the Prove2Me goal. -/
noncomputable def diagonal (a : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ)^n / Real.Gamma (a*n+a)

/-- The Prove2Me form of Remark 5(b). -/
theorem strict_increase (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    diagonal a < diagonal b :=
  diagonal_strictMono ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

/-! ### The limits at the endpoints -/

private theorem kernel_bounds (s : ℝ) : 0 ≤ kernel s ∧ kernel s ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Real.add_one_le_exp s])⟩

private theorem norm_pairedKernel_le (s : ℝ) : ‖pairedKernel s‖ ≤ 1 := by
  have h₁ := kernel_bounds s
  have h₂ := kernel_bounds (-s)
  rw [pairedKernel, Real.norm_of_nonneg (by linarith)]
  linarith

private theorem continuous_kernel : Continuous kernel := by
  unfold kernel
  fun_prop

private theorem continuous_pairedKernel : Continuous pairedKernel := by
  have := continuous_kernel
  unfold pairedKernel
  fun_prop

private theorem pairedKernel_tendsto_atTop : Tendsto pairedKernel atTop (𝓝 0) := by
  have h₁ : Tendsto kernel atTop (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine (h.comp Real.tendsto_exp_atTop).congr fun s => ?_
    simp [kernel, sub_eq_add_neg, Real.exp_add]
  have h₂ : Tendsto (fun s => kernel (-s)) atTop (𝓝 0) := by
    refine squeeze_zero (fun s => (kernel_bounds _).1) (fun s => ?_)
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-s)])
  change Tendsto (fun s => (kernel s + kernel (-s)) / 2) atTop (𝓝 0)
  simpa using (h₁.add h₂).div_const 2

/-- Dominated convergence in the paired integral. -/
private theorem pairedIntegral_tendsto {f : Filter ℝ} [f.IsCountablyGenerated] {L : ℝ}
    (h : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, Tendsto (fun a => pairedKernel (logQuantile a u)) f (𝓝 L)) :
    Tendsto pairedIntegral f (𝓝 L) := by
  have hL : L = 2 * ∫ _ in Ioo (1 / 2 : ℝ) 1, L := by
    simp
    norm_num
    ring
  rw [hL]
  refine Tendsto.const_mul 2 (tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun a => ?_)
    ⟨1, Eventually.of_forall fun a => ae_of_all _ fun u => norm_pairedKernel_le _⟩ ?_)
  · exact (continuous_pairedKernel.measurable.comp
      (measurable_logQuantile a)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using h u hu

/-- The diagonal value is the integral of `r e^(-r)` against Pollard's density. -/
theorem diagonal_eq_densityIntegral {a : ℝ} (ha : a ∈ Ioo 0 1) :
    mittagLeffler a a (-1) = ∫ r in Ioi 0, density a r * (r * Real.exp (-r)) := by
  have hd : IntegrableOn (density a) (Ioi 0) :=
    .of_integral_ne_zero (by rw [integral_density ha]; exact one_ne_zero)
  have hmeas (x : ℝ) : AEStronglyMeasurable (fun r => Real.exp (-(x * r)) * density a r)
      (volume.restrict (Ioi 0)) :=
    AEStronglyMeasurable.mul (by fun_prop) hd.1
  have hle {r x : ℝ} (hr : 0 < r) (hx : 1 / 2 < x) : r * Real.exp (-(x * r)) ≤ 2 := by
    have h := Real.add_one_le_exp (x * r)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hint : Integrable (fun r => Real.exp (-(1 * r)) * density a r)
      (volume.restrict (Ioi 0)) := by
    refine hd.norm.mono' (hmeas 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := fun x r => Real.exp (-(x * r)) * density a r)
    (F' := fun x r => -(r * Real.exp (-(x * r))) * density a r)
    (bound := fun r => 2 * ‖density a r‖) (x₀ := 1) (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    (Eventually.of_forall hmeas) hint
    (AEStronglyMeasurable.mul (by fun_prop) hd.1) ?_ (hd.norm.const_mul 2) ?_).2
  · have hser := (mittagLeffler_at_one_hasDerivAt ha.1).congr_of_eventuallyEq
      ((lt_mem_nhds (zero_lt_one (α := ℝ))).mono fun x hx => (pollard_formula ha hx.le).symm)
    have h := hser.unique hder
    rw [← neg_neg (mittagLeffler a a (-1)), h, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [one_mul]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr x hx
    have hr' : 0 < r := hr
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hle hr hx) (norm_nonneg _)
  · refine ae_of_all _ fun r x _ => ?_
    have h : HasDerivAt (fun y : ℝ => -(y * r)) (-r) x := by
      simpa using ((hasDerivAt_id x).mul_const r).fun_neg
    convert h.exp.mul_const (density a r) using 1
    ring

private theorem diagonal_eq_pairedIntegral {a : ℝ} (ha : a ∈ Ioo 0 1) :
    mittagLeffler a a (-1) = pairedIntegral a :=
  (diagonal_eq_densityIntegral ha).trans (densityIntegral_eq_pairedIntegral ha)

private theorem logQuantile_tendsto_atTop {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) 1) :
    Tendsto (fun a => logQuantile a u) (𝓝[>] 0) atTop := by
  have hv : 0 < 1 - u := by linarith [hu.2]
  have hu0 : 0 < u := by linarith [hu.1]
  have hsinc (c : ℝ) (hc : 0 < c) :
      Tendsto (fun a => Real.log (Real.sin (c * a) / a)) (𝓝[>] 0) (𝓝 (Real.log c)) := by
    have hd : HasDerivAt (fun a => Real.sin (c * a)) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
    have := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
    refine ((Real.continuousAt_log hc.ne').tendsto.comp this).congr fun a => ?_
    simp [slope_def_field]
  have hnum := (hsinc (Real.pi * u) (by positivity)).sub
    (hsinc (Real.pi * (1 - u)) (by positivity))
  have hpos : 0 < Real.log (Real.pi * u) - Real.log (Real.pi * (1 - u)) :=
    sub_pos.mpr (Real.log_lt_log (by positivity)
      (mul_lt_mul_of_pos_left (by linarith [hu.1]) Real.pi_pos))
  refine (hnum.pos_mul_atTop hpos tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with a ha
  have hs (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1) : Real.sin (Real.pi * c * a) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · exact mul_pos (mul_pos Real.pi_pos hc.1) ha.1
    · have : c * a < 1 := by nlinarith [hc.1, hc.2, ha.1, ha.2]
      nlinarith [Real.pi_pos]
  rw [Real.log_div (hs u ⟨hu0, hu.2⟩) ha.1.ne',
    Real.log_div (hs (1 - u) ⟨hv, by linarith⟩) ha.1.ne', sub_sub_sub_cancel_right, logQuantile,
    div_eq_mul_inv]

/-- The diagonal value `E_{a,a}(-1)` tends to zero as `a` decreases to zero. -/
theorem diagonal_tendsto_zero :
    Tendsto (fun a => mittagLeffler a a (-1)) (𝓝[>] 0) (𝓝 0) := by
  refine (pairedIntegral_tendsto fun u hu =>
    pairedKernel_tendsto_atTop.comp (logQuantile_tendsto_atTop hu)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with a ha
  exact (diagonal_eq_pairedIntegral ha).symm

/-- The diagonal value `E_{a,a}(-1)` tends to `e⁻¹` as `a` increases to one. -/
theorem diagonal_tendsto_exp_neg_one :
    Tendsto (fun a => mittagLeffler a a (-1)) (𝓝[<] 1) (𝓝 (Real.exp (-1))) := by
  refine (pairedIntegral_tendsto fun u hu => ?_).congr' ?_
  · have hs : Real.sin (Real.pi * (1 - u)) = Real.sin (Real.pi * u) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    have hpos : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (by linarith [hu.1])) (by nlinarith [hu.2, Real.pi_pos])
    have hq : ContinuousAt (fun a => logQuantile a u) 1 := by
      unfold logQuantile
      refine ContinuousAt.div (ContinuousAt.sub (ContinuousAt.log (by fun_prop) ?_)
        (ContinuousAt.log (by fun_prop) ?_)) continuousAt_id one_ne_zero
      · rw [mul_one]
        exact hpos.ne'
      · rw [mul_one, hs]
        exact hpos.ne'
    have h := (continuous_pairedKernel.continuousAt.comp hq).tendsto
    have hv : pairedKernel (logQuantile 1 u) = Real.exp (-1) := by
      simp [logQuantile, hs, pairedKernel, kernel]
    simp only [Function.comp_def, hv] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with a ha
    exact (diagonal_eq_pairedIntegral ha).symm

end FerreiraSimonPollard
