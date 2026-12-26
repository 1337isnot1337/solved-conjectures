import Mathlib
import Definitions.Def_Prove2MeDiagonalMittagLeffler

-- ==== BEGIN FerreiraSimonDiagonal ====

/-!
# Ferreira–Simon's diagonal Mittag–Leffler conjecture

The paired Lamperti integral is strictly increasing on `(0, 1)`. Its equality to the
diagonal Mittag–Leffler series follows from Pollard’s one-parameter representation near one.
The representation is an explicit hypothesis of the final reduction.
-/

open MeasureTheory Set
open scoped Interval

namespace FerreiraSimonDiagonal

noncomputable def logQuantile (a u : ℝ) : ℝ :=
  (Real.log (Real.sin (Real.pi * u * a)) -
    Real.log (Real.sin (Real.pi * (1 - u) * a))) / a

noncomputable def kernel (s : ℝ) : ℝ :=
  Real.exp (s - Real.exp s)

noncomputable def pairedKernel (s : ℝ) : ℝ :=
  (kernel s + kernel (-s)) / 2

noncomputable def pairedIntegral (a : ℝ) : ℝ :=
  2 * ∫ u in Ioo (1 / 2 : ℝ) 1, pairedKernel (logQuantile a u)

private noncomputable def auxiliary (z : ℝ) : ℝ :=
  z * Real.cos z / Real.sin z - Real.log (Real.sin z)

private theorem auxiliary_hasDerivAt {z : ℝ} (h : Real.sin z ≠ 0) :
    HasDerivAt auxiliary (-z / Real.sin z ^ 2) z := by
  have hd := (((hasDerivAt_id z).mul (Real.hasDerivAt_cos z)).div
    (Real.hasDerivAt_sin z) h).sub ((Real.hasDerivAt_sin z).log h)
  convert hd using 1
  all_goals try rfl
  simp only [Pi.mul_apply, id_eq]
  field_simp
  have hsq := congrArg (fun x : ℝ => z * x) (Real.sin_sq_add_cos_sq z)
  nlinarith

private theorem auxiliary_strictAnti : StrictAntiOn auxiliary (Ioo 0 Real.pi) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
  · intro z hz
    exact (auxiliary_hasDerivAt (Real.sin_pos_of_mem_Ioo hz).ne').continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioo] at hz
    rw [(auxiliary_hasDerivAt (Real.sin_pos_of_mem_Ioo hz).ne').deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hz.1)
      (sq_pos_of_ne_zero (Real.sin_pos_of_mem_Ioo hz).ne')

private theorem angle_mem {a u : ℝ} (ha : a ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    Real.pi * u * a ∈ Ioo 0 Real.pi :=
  ⟨mul_pos (mul_pos Real.pi_pos hu.1) ha.1,
    calc
      Real.pi * u * a < Real.pi * 1 * a :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hu.2 Real.pi_pos) ha.1
      _ < Real.pi := by simpa using mul_lt_mul_of_pos_left ha.2 Real.pi_pos⟩

private theorem logQuantile_hasDerivAt {a u : ℝ} (ha : a ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun b => logQuantile b u)
      ((auxiliary (Real.pi * u * a) - auxiliary (Real.pi * (1 - u) * a)) / a ^ 2) a := by
  have huv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hs := (Real.sin_pos_of_mem_Ioo (angle_mem ha hu)).ne'
  have ht := (Real.sin_pos_of_mem_Ioo (angle_mem ha huv)).ne'
  have hlog (c : ℝ) (hc : Real.sin (c * a) ≠ 0) :=
    ((Real.hasDerivAt_sin (c * a)).comp a ((hasDerivAt_id a).const_mul c)).log hc
  have hd := ((hlog (Real.pi * u) hs).sub (hlog (Real.pi * (1 - u)) ht)).div
    (hasDerivAt_id a) ha.1.ne'
  convert hd using 1
  all_goals try rfl
  simp only [auxiliary, id_eq, Function.comp_apply, Pi.sub_apply]
  ring

private theorem logQuantile_strictAnti {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) 1) :
    StrictAntiOn (fun a => logQuantile a u) (Ioo 0 1) := by
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have huv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu'.1]⟩
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
  · intro a ha
    exact (logQuantile_hasDerivAt ha hu').continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioo] at ha
    rw [(logQuantile_hasDerivAt ha hu').deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero ha.1.ne')
    apply sub_neg.mpr
    apply auxiliary_strictAnti (angle_mem ha huv) (angle_mem ha hu')
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith [hu.1]) Real.pi_pos) ha.1

private theorem logQuantile_pos {a u : ℝ} (ha : a ∈ Ioo 0 1) (hu : u ∈ Ioo (1 / 2 : ℝ) 1) :
    0 < logQuantile a u := by
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have huv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu'.1]⟩
  apply div_pos _ ha.1
  apply sub_pos.mpr
  apply Real.log_lt_log (Real.sin_pos_of_mem_Ioo (angle_mem ha huv))
  rw [← sub_pos, Real.sin_sub_sin]
  have hsum : Real.pi * u * a + Real.pi * (1 - u) * a = Real.pi * a := by ring
  apply mul_pos (mul_pos (by norm_num) _) _
  · apply Real.sin_pos_of_pos_of_lt_pi
    · have h : Real.pi * (1 - u) * a < Real.pi * u * a :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith [hu.1]) Real.pi_pos) ha.1
      linarith
    · linarith [(angle_mem ha hu').2, (angle_mem ha huv).1, Real.pi_pos]
  · rw [hsum]
    apply Real.cos_pos_of_mem_Ioo
    have h0 := mul_pos Real.pi_pos ha.1
    have h1 := mul_lt_mul_of_pos_left ha.2 Real.pi_pos
    simp only [mul_one] at h1
    constructor <;> linarith [Real.pi_pos]

private theorem kernel_hasDerivAt (s : ℝ) :
    HasDerivAt kernel (Real.exp (s - Real.exp s) * (1 - Real.exp s)) s := by
  change HasDerivAt (fun x => Real.exp (x - Real.exp x)) _ s
  simpa using ((hasDerivAt_id s).sub (Real.hasDerivAt_exp s)).exp

private theorem pairedKernel_strictAnti : StrictAntiOn pairedKernel (Ioi 0) := by
  have hd (s : ℝ) := ((kernel_hasDerivAt s).add
    ((kernel_hasDerivAt (-s)).comp s (hasDerivAt_neg s))).div_const 2
  apply strictAntiOn_of_deriv_neg (convex_Ioi ..)
  · intro s _
    exact (hd s).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change 0 < s at hs
    change deriv (fun t => (kernel + kernel ∘ Neg.neg) t / 2) s < 0
    rw [(hd s).deriv]
    apply div_neg_of_neg_of_pos _ (by norm_num)
    apply add_neg
    · exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (sub_neg.mpr ((Real.one_lt_exp_iff).mpr hs))
    · exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _)
        (sub_pos.mpr ((Real.exp_lt_one_iff).mpr (neg_neg_of_pos hs)))) (by norm_num)

private theorem kernel_bounds (s : ℝ) : 0 ≤ kernel s ∧ kernel s ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (sub_nonpos.mpr (by linarith [Real.add_one_le_exp s]))⟩

private theorem measurable_logQuantile (a : ℝ) : Measurable (logQuantile a) := by
  unfold logQuantile
  fun_prop

private theorem continuous_pairedKernel : Continuous pairedKernel := by
  unfold pairedKernel kernel
  fun_prop

private theorem integrable_comp_pairedKernel (a : ℝ) :
    IntegrableOn (fun u => pairedKernel (logQuantile a u)) (Ioo (1 / 2 : ℝ) 1) := by
  apply volume.integrableOn_of_bounded (M := 1)
  · simp
  · exact (continuous_pairedKernel.measurable.comp (measurable_logQuantile a)).aestronglyMeasurable
  · filter_upwards [] with u
    have h₁ := kernel_bounds (logQuantile a u)
    have h₂ := kernel_bounds (-logQuantile a u)
    rw [Real.norm_eq_abs, pairedKernel, abs_of_nonneg (div_nonneg (add_nonneg h₁.1 h₂.1) (by norm_num))]
    linarith [h₁.2, h₂.2]

/-- The reciprocal-paired Lamperti integral increases strictly with the parameter. -/
theorem pairedIntegral_strictMono : StrictMonoOn pairedIntegral (Ioo 0 1) := by
  intro a ha b hb hab
  have hlt (u : ℝ) (hu : u ∈ Ioo (1 / 2 : ℝ) 1) :
      pairedKernel (logQuantile a u) < pairedKernel (logQuantile b u) :=
    pairedKernel_strictAnti (logQuantile_pos hb hu) (logQuantile_pos ha hu)
      (logQuantile_strictAnti hu ha hb hab)
  unfold pairedIntegral
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  let μ := volume.restrict (Ioo (1 / 2 : ℝ) 1)
  have hf := integrable_comp_pairedKernel a
  have hg := integrable_comp_pairedKernel b
  rw [← sub_pos, ← integral_sub hg hf, integral_pos_iff_support_of_nonneg_ae]
  · apply pos_iff_ne_zero.mpr
    have hpos : μ (Ioo (1 / 2 : ℝ) 1) ≠ 0 := by
      simp [μ, Measure.restrict_apply, measurableSet_Ioo, Real.volume_Ioo]
      norm_num
    exact mt (measure_mono_null fun u hu => (sub_pos.mpr (hlt u hu)).ne') hpos
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using (sub_pos.mpr (hlt u hu)).le
  · exact hg.sub hf

private noncomputable def sineRatio (a u : ℝ) : ℝ :=
  Real.sin (Real.pi * u * a) / Real.sin (Real.pi * (1 - u) * a)

private theorem sineRatio_pos {a u : ℝ} (ha : a ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    0 < sineRatio a u :=
  div_pos (Real.sin_pos_of_mem_Ioo (angle_mem ha hu))
    (Real.sin_pos_of_mem_Ioo (angle_mem ha ⟨by linarith [hu.2], by linarith [hu.1]⟩))

private theorem sineRatio_deriv {a u : ℝ} (ha : a ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (sineRatio a)
      (Real.pi * a * Real.sin (Real.pi * a) / Real.sin (Real.pi * (1 - u) * a) ^ 2) u := by
  have hv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hp := (((hasDerivAt_id u).const_mul Real.pi).mul_const a).sin
  have hq := ((((hasDerivAt_id u).const_sub 1).const_mul Real.pi).mul_const a).sin
  convert hp.div hq (Real.sin_pos_of_mem_Ioo (angle_mem ha hv)).ne' using 1
  all_goals try rfl
  simp only [id]
  rw [show Real.pi * a = Real.pi * u * a + Real.pi * (1 - u) * a by ring, Real.sin_add]
  ring

private theorem sineRatio_monotone {a : ℝ} (ha : a ∈ Ioo 0 1) :
    StrictMonoOn (sineRatio a) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · exact fun _ hu => (sineRatio_deriv ha hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(sineRatio_deriv ha hu).deriv]
    have hs := Real.sin_pos_of_mem_Ioo (angle_mem ha
      (show 1 - u ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hu.2], by linarith [hu.1]⟩))
    have hpa := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1)
      (by simpa using mul_lt_mul_of_pos_left ha.2 Real.pi_pos)
    exact div_pos (mul_pos (mul_pos Real.pi_pos ha.1) hpa) (sq_pos_of_ne_zero hs.ne')

private theorem sineRatio_image {a : ℝ} (ha : a ∈ Ioo 0 1) :
    sineRatio a '' Ioo 0 1 = Ioi 0 := by
  refine subset_antisymm (by rintro _ ⟨u, hu, rfl⟩; exact sineRatio_pos ha hu) ?_
  intro y hy
  change 0 < y at hy
  let f := fun u : ℝ => Real.sin (Real.pi * u * a) - y * Real.sin (Real.pi * (1 - u) * a)
  have hfc : Continuous f := by fun_prop
  have hpa := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1)
    (by simpa using mul_lt_mul_of_pos_left ha.2 Real.pi_pos)
  have hm : 0 ∈ Ioo (f 0) (f 1) := by
    simp only [f, mul_zero, zero_mul, Real.sin_zero, sub_zero, sub_self, mul_one, zero_sub]
    exact ⟨neg_neg_of_pos (mul_pos hy hpa), hpa⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo zero_le_one hfc.continuousOn hm
  refine ⟨u, hu, (div_eq_iff ?_).mpr (sub_eq_zero.mp hu0)⟩
  exact (Real.sin_pos_of_mem_Ioo (angle_mem ha
    (show 1 - u ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hu.2], by linarith [hu.1]⟩))).ne'

private noncomputable def denominator (a y : ℝ) : ℝ :=
  y ^ 2 + 2 * Real.cos (Real.pi * a) * y + 1

private theorem denominator_ratio {a u : ℝ} (ha : a ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    denominator a (sineRatio a u) =
      Real.sin (Real.pi * a) ^ 2 / Real.sin (Real.pi * (1 - u) * a) ^ 2 := by
  have hv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hs := (Real.sin_pos_of_mem_Ioo (angle_mem ha hv)).ne'
  let x := Real.pi * u * a
  let y := Real.pi * (1 - u) * a
  have hab : Real.pi * a = x + y := by dsimp [x, y]; ring
  have hsy : Real.sin y ≠ 0 := hs
  change (Real.sin x / Real.sin y) ^ 2 +
    2 * Real.cos (Real.pi * a) * (Real.sin x / Real.sin y) + 1 =
      Real.sin (Real.pi * a) ^ 2 / Real.sin y ^ 2
  have htrig : Real.sin x ^ 2 + 2 * Real.cos (Real.pi * a) * Real.sin x * Real.sin y +
      Real.sin y ^ 2 = Real.sin (Real.pi * a) ^ 2 := by
    rw [hab, Real.cos_add, Real.sin_add]
    have hx := congrArg (fun z : ℝ => z * Real.sin y ^ 2) (Real.sin_sq_add_cos_sq x)
    have hy := congrArg (fun z : ℝ => z * Real.sin x ^ 2) (Real.sin_sq_add_cos_sq y)
    nlinarith
  field_simp [hsy]
  linarith

/-- Pollard's density on the positive half-line. -/
noncomputable def density (a r : ℝ) : ℝ :=
  (Real.sin (Real.pi * a) / Real.pi) * r ^ (a - 1) / denominator a (r ^ a)

/-- The sine quantile sends the uniform integral to the integral against Pollard's density. -/
theorem integral_density_eq_quantile {a : ℝ} (ha : a ∈ Ioo 0 1) (f : ℝ → ℝ) :
    (∫ r in Ioi 0, density a r * f r) =
      ∫ u in Ioo 0 1, f (Real.exp (logQuantile a u)) := by
  let g := fun y : ℝ =>
    (Real.sin (Real.pi * a) / (Real.pi * a) / denominator a y) * f (y ^ a⁻¹)
  have hpow := integral_comp_rpow_Ioi_of_pos (g := g) ha.1
  calc
    (∫ r in Ioi 0, density a r * f r) = ∫ r in Ioi 0, (a * r ^ (a - 1)) • g (r ^ a) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp only [g, smul_eq_mul, Real.rpow_rpow_inv hr.le ha.1.ne', density]
      field_simp [ha.1.ne', Real.pi_pos.ne']
    _ = ∫ y in Ioi 0, g y := hpow
    _ = _ := by
      rw [← sineRatio_image ha, integral_image_eq_integral_deriv_smul_of_monotoneOn
        measurableSet_Ioo (fun _ hu => (sineRatio_deriv ha hu).hasDerivWithinAt)
        (sineRatio_monotone ha).monotoneOn]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have hv : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hs := (Real.sin_pos_of_mem_Ioo (angle_mem ha hv)).ne'
      have hpa := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1)
        (by simpa using mul_lt_mul_of_pos_left ha.2 Real.pi_pos)
      have hq : (sineRatio a u) ^ a⁻¹ = Real.exp (logQuantile a u) := by
        rw [Real.rpow_def_of_pos (sineRatio_pos ha hu), logQuantile, sineRatio,
          Real.log_div (Real.sin_pos_of_mem_Ioo (angle_mem ha hu)).ne' hs, div_eq_mul_inv]
      simp only [g, smul_eq_mul, hq, denominator_ratio ha hu]
      have he : Real.pi * a * Real.sin (Real.pi * a) / Real.sin (Real.pi * (1 - u) * a) ^ 2 *
          (Real.sin (Real.pi * a) / (Real.pi * a) /
            (Real.sin (Real.pi * a) ^ 2 / Real.sin (Real.pi * (1 - u) * a) ^ 2)) = 1 := by
        have hs' : Real.sin (Real.pi * a * (1 - u)) ≠ 0 := by
          convert hs using 2
          ring
        field_simp [hs, hs', hpa.ne', ha.1.ne', Real.pi_pos.ne']
      rw [← mul_assoc, he, one_mul]

private theorem logQuantile_reflect (a u : ℝ) :
    logQuantile a (1 - u) = -logQuantile a u := by
  unfold logQuantile
  rw [sub_sub_cancel, ← neg_div, neg_sub]

private theorem integrable_kernel (a : ℝ) :
    IntegrableOn (fun u => kernel (logQuantile a u)) (Ioo 0 1) := by
  apply volume.integrableOn_of_bounded (M := 1)
  · simp
  · exact ((show Continuous kernel by unfold kernel; fun_prop).measurable.comp
      (measurable_logQuantile a)).aestronglyMeasurable
  · filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds _).1]
    exact (kernel_bounds _).2

/-- The diagonal integral against Pollard's density agrees with the paired integral. -/
theorem densityIntegral_eq_pairedIntegral {a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∫ r in Ioi 0, density a r * (r * Real.exp (-r))) = pairedIntegral a := by
  rw [integral_density_eq_quantile ha]
  simp only [← Real.exp_add, ← sub_eq_add_neg]
  change (∫ u in Ioo 0 1, kernel (logQuantile a u)) = _
  let f := fun u => kernel (logQuantile a u)
  have hfull := integrable_kernel a
  have hi₁ : IntervalIntegrable f volume 0 (1/2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (hfull.mono_set (Ioo_subset_Ioo_right (by norm_num)))
  have hi₂ : IntervalIntegrable f volume (1/2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (hfull.mono_set (Ioo_subset_Ioo_left (by norm_num)))
  have href : (∫ u in 0..(1/2 : ℝ), f u) = ∫ u in (1/2 : ℝ)..1, f (1 - u) := by
    rw [intervalIntegral.integral_comp_sub_left f 1]
    norm_num
  have hf₂ : IntegrableOn f (Ioo (1/2 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi₂
  have hg₂ : IntegrableOn (fun u => kernel (-logQuantile a u)) (Ioo (1/2 : ℝ) 1) := by
    apply volume.integrableOn_of_bounded (M := 1)
    · simp
    · exact ((show Continuous kernel by unfold kernel; fun_prop).measurable.comp
        (measurable_logQuantile a).neg).aestronglyMeasurable
    · filter_upwards [] with u
      rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds _).1]
      exact (kernel_bounds _).2
  change (∫ u in Ioo 0 1, f u) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, href]
  simp only [intervalIntegral.integral_of_le (show (1/2 : ℝ) ≤ 1 by norm_num),
    integral_Ioc_eq_integral_Ioo, f, logQuantile_reflect, pairedIntegral, pairedKernel]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  have hsum := integral_add hf₂ hg₂
  dsimp only [f] at hsum
  have hsum' := hsum
  simp only [div_eq_mul_inv, one_mul] at hsum' ⊢
  rw [hsum']
  ring

/-- Strict monotonicity of the integral that represents the diagonal value in the analytic proof. -/
theorem densityIntegral_strictMono :
    StrictMonoOn (fun a => ∫ r in Ioi 0, density a r * (r * Real.exp (-r))) (Ioo 0 1) := by
  intro a ha b hb hab
  dsimp only
  rw [densityIntegral_eq_pairedIntegral ha, densityIntegral_eq_pairedIntegral hb]
  exact pairedIntegral_strictMono ha hb hab


/-- The real two-parameter Mittag–Leffler series. -/
noncomputable def mittagLeffler (a b z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n / Real.Gamma (a * n + b)

private theorem gamma_lower_bound {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    Real.exp (-(R + 1)) * R ^ t ≤ Real.Gamma (t + 1) := by
  rw [Real.Gamma_eq_integral (show 0 < t + 1 by linarith), add_sub_cancel_right]
  let g := fun x : ℝ => Real.exp (-x) * x ^ t
  have hgi : IntegrableOn g (Ioi 0) := by
    simpa [g] using Real.GammaIntegral_convergent (show 0 < t + 1 by linarith)
  have hsub : Ioc R (R + 1) ⊆ Ioi 0 := fun x hx => hR.trans hx.1
  calc
    _ = ∫ _ in Ioc R (R + 1), Real.exp (-(R + 1)) * R ^ t := by
      simp
    _ ≤ ∫ x in Ioc R (R + 1), g x := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) (hgi.mono_set hsub) measurableSet_Ioc
      intro x hx
      exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hx.2))
        (Real.rpow_le_rpow hR.le hx.1.le ht) (Real.rpow_nonneg hR.le _) (Real.exp_pos _).le
    _ ≤ ∫ x in Ioi 0, g x := by
      apply setIntegral_mono_set hgi _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)

private theorem coeff_bound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (Real.Gamma (a * n + 1))⁻¹ ≤ Real.exp ((4 : ℝ) ^ a⁻¹ + 1) * (1 / 4 : ℝ) ^ n := by
  let R := (4 : ℝ) ^ a⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hl := gamma_lower_bound hR (mul_nonneg ha.le (Nat.cast_nonneg n))
  have hp : 0 < Real.exp (-(R + 1)) * R ^ (a * n) := by positivity
  calc
    _ ≤ (Real.exp (-(R + 1)) * R ^ (a * n))⁻¹ := inv_anti₀ hp hl
    _ = _ := by
      rw [mul_inv, Real.exp_neg, inv_inv, Real.rpow_mul hR.le, show R ^ a = 4 by
        exact Real.rpow_inv_rpow (by norm_num) ha.ne', Real.rpow_natCast]
      simp [R, inv_pow, one_div]

private theorem mittagLeffler_deriv_real {a : ℝ} (ha : 0 < a) :
    HasDerivAt (mittagLeffler a 1) (mittagLeffler a a (-1) / a) (-1) := by
  let C := Real.exp ((4 : ℝ) ^ a⁻¹ + 1)
  let g := fun (n : ℕ) (x : ℝ) => x ^ n / Real.Gamma (a * n + 1)
  let g' := fun (n : ℕ) (x : ℝ) => n * x ^ (n - 1) / Real.Gamma (a * n + 1)
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (g n) (g' n x) x := by
    simpa [g, g'] using ((hasDerivAt_id x).pow n).div_const (Real.Gamma (a * n + 1))
  have hu : Summable (fun n : ℕ => C * (n * (1 / 2 : ℝ) ^ n)) := by
    simpa using ((summable_norm_pow_mul_geometric_of_norm_lt_one 1
      (r := (1 / 2 : ℝ)) (by norm_num)).mul_left C)
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-2 : ℝ) 2) :
      ‖g' n x‖ ≤ C * (n * (1 / 2 : ℝ) ^ n) := by
    have hG := Real.Gamma_pos_of_pos (show 0 < a * n + 1 by positivity)
    have hx' : |x| ≤ 2 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    have hbase : |x| ^ (n - 1) ≤ (2 : ℝ) ^ n :=
      (pow_le_pow_left₀ (abs_nonneg _) hx' _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg n))
      (coeff_bound ha n) (inv_nonneg.mpr hG.le) (by positivity : 0 ≤ n * (2 : ℝ) ^ n)
    simp only [g', Real.norm_eq_abs, div_eq_mul_inv, abs_mul, Nat.abs_cast, abs_pow,
      abs_of_pos (inv_pos.mpr hG)]
    refine hprod.trans_eq ?_
    simp only [one_mul]
    rw [show (2 : ℝ)⁻¹ = 2 * (1/4) by norm_num, mul_pow]
    dsimp [C]
    ring
  have h0 : Summable (fun n : ℕ => g n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    simp [g, zero_pow (by simpa using hn : n ≠ 0)]
  have hds := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo ..).isPreconnected
    (fun n x _ => hd n x) hbound (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num) h0
    (show (-1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
  have hs : Summable (fun n => g' n (-1)) :=
    .of_norm_bounded hu fun n => hbound n (-1) (by norm_num)
  have he : (∑' n, g' n (-1)) = mittagLeffler a a (-1) / a := by
    rw [hs.tsum_eq_zero_add, show g' 0 (-1) = 0 by simp [g'], zero_add]
    unfold mittagLeffler
    rw [← tsum_div_const]
    apply tsum_congr
    intro n
    have hpos : 0 < a * (n + 1 : ℕ) := mul_pos ha (by positivity)
    have hG := (Real.Gamma_pos_of_pos hpos).ne'
    simp only [g', Nat.add_sub_cancel]
    rw [show a * n + a = a * (n + 1 : ℕ) by push_cast; ring,
      Real.Gamma_add_one hpos.ne']
    field_simp [ha.ne', hG, hpos.ne']
  rw [he] at hds
  exact hds

/-- The derivative at one of the one-parameter series evaluated at the negative power. -/
theorem mittagLeffler_at_one_hasDerivAt {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ => mittagLeffler a 1 (-(x ^ a))) (-mittagLeffler a a (-1)) 1 := by
  have hp := (Real.hasDerivAt_rpow_const (p := a) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))).neg
  have hp' : HasDerivAt (fun x : ℝ => -(x ^ a)) (-a) 1 := by
    change HasDerivAt (-(fun x : ℝ => x ^ a)) (-a) 1
    simpa only [Real.one_rpow, mul_one] using hp
  have hd : HasDerivAt (mittagLeffler a 1) (mittagLeffler a a (-1) / a) (-(1 : ℝ) ^ a) := by
    simpa only [Real.one_rpow] using mittagLeffler_deriv_real ha
  convert hd.comp 1 hp' using 1
  all_goals try rfl
  calc
    -mittagLeffler a a (-1) = -(mittagLeffler a a (-1) / a * a) := by
      rw [div_mul_cancel₀ _ ha.ne']
    _ = mittagLeffler a a (-1) / a * -a := by ring

private theorem quantileLaplace_deriv (a : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ u in Ioo 0 1, Real.exp (-x * Real.exp (logQuantile a u)))
      (-(∫ u in Ioo 0 1, Real.exp (logQuantile a u) * Real.exp (-Real.exp (logQuantile a u)))) 1 := by
  let q := fun u => Real.exp (logQuantile a u)
  have hq : Measurable q := Real.continuous_exp.measurable.comp (measurable_logQuantile a)
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Measure.restrict_apply, Real.volume_Ioo]⟩
  have h (u : ℝ) : 0 < q u := Real.exp_pos _
  have hm (x : ℝ) : Measurable (fun u => Real.exp (-x * q u)) := by fun_prop
  have hm' : Measurable (fun u => -q u * Real.exp (-(1 : ℝ) * q u)) :=
    hq.neg.mul (hm 1)
  have h₁ : Integrable (fun u => Real.exp (-(1 : ℝ) * q u)) μ := by
    refine Integrable.of_bound (hm 1).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro u
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [h u])
  have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := fun x u => Real.exp (-x * q u))
      (F' := fun x u => -q u * Real.exp (-x * q u)) (bound := fun _ => 2)
      (s := Ioi (1 / 2 : ℝ)) (x₀ := 1) (Ioi_mem_nhds (by norm_num))
      (Filter.Eventually.of_forall fun x => (hm x).aestronglyMeasurable) h₁ hm'.aestronglyMeasurable
      ?_ (integrable_const _) ?_).2
  · simpa [μ, q, neg_mul, integral_neg] using hi
  · filter_upwards [] with u using fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h u).le)
        (Real.exp_pos _).le), neg_mul, neg_neg]
      have haux := kernel_bounds (Real.log (x * q u))
      have hx' : (1/2 : ℝ) < x := hx
      have hpos : 0 < x * q u := mul_pos (by linarith) (h u)
      have hh : x * (q u * Real.exp (-x * q u)) ≤ 1 := by
        simpa [kernel, sub_eq_add_neg, Real.exp_add, Real.exp_log hpos, mul_assoc] using haux.2
      nlinarith [mul_nonneg (show 0 ≤ x - 1/2 by linarith)
        (mul_nonneg (h u).le (Real.exp_pos (-x * q u)).le)]
  · filter_upwards [] with u x _
    have hd := (((hasDerivAt_id x).neg).mul_const (q u)).exp
    simpa [mul_comm] using hd

/-- Pollard's representation near one, expressed for the one-parameter series. -/
def PollardRepresentation : Prop :=
  ∀ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ x : ℝ in nhds 1,
    mittagLeffler a 1 (-(x ^ a)) = ∫ r in Ioi 0, density a r * Real.exp (-x * r)

/-- Pollard's representation, together with the checked integral comparison, implies Remark 5(b). -/
theorem diagonal_strictMono_of_pollard (pollard : PollardRepresentation) :
    StrictMonoOn (fun a => mittagLeffler a a (-1)) (Ioo 0 1) := by
  have he (a : ℝ) (ha : a ∈ Ioo 0 1) :
      mittagLeffler a a (-1) = ∫ r in Ioi 0, density a r * (r * Real.exp (-r)) := by
    have hlocal := (pollard a ha).mono fun x hx => hx.trans (integral_density_eq_quantile ha _)
    have hd := (quantileLaplace_deriv a).congr_of_eventuallyEq hlocal
    have hh := (mittagLeffler_at_one_hasDerivAt ha.1).unique hd
    rw [integral_density_eq_quantile ha]
    exact neg_injective hh
  intro a ha b hb hab
  dsimp only
  rw [he a ha, he b hb]
  exact densityIntegral_strictMono ha hb hab

end FerreiraSimonDiagonal
-- ==== END FerreiraSimonDiagonal ====

-- ==== BEGIN FerreiraSimonPollard ====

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

private theorem integral_comp_exp_univ (g : ℝ → ℝ) :
    ∫ x : ℝ, Real.exp x * g (Real.exp x) = ∫ y in Set.Ioi 0, g y := by
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun x : ℝ => Real.exp x)
    (f' := fun x : ℝ => Real.exp x) (s := Set.univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (fun x _ y _ h => Real.exp_injective h) g
  have himg : (fun x : ℝ => Real.exp x) '' Set.univ = Set.Ioi 0 := by
    simpa [Set.image_univ] using Real.range_exp
  rw [himg] at h
  simpa [abs_of_pos (Real.exp_pos _), smul_eq_mul] using h.symm

private theorem integrable_density_exp {a s : ℝ} (ha : a ∈ Ioo 0 1) (hs : 0 < s) :
    Integrable fun x : ℝ => Real.exp x * (density a (Real.exp x) * (s + Real.exp x)⁻¹) := by
  have h : Integrable fun x : ℝ => Real.exp x * density a (Real.exp x) := by
    refine .of_integral_ne_zero ?_
    have := integral_comp_exp_univ (density a)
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
  have hcv := integral_comp_exp_univ fun r => density a r * (s + r)⁻¹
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
    all_goals try rfl
    all_goals try ring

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
-- ==== END FerreiraSimonPollard ====

theorem solution (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Prove2MeDiagonalMittagLeffler.diagonal a < Prove2MeDiagonalMittagLeffler.diagonal b := by
  simpa [Prove2MeDiagonalMittagLeffler.diagonal, FerreiraSimonPollard.diagonal]
    using FerreiraSimonPollard.strict_increase a b ha hab hb
