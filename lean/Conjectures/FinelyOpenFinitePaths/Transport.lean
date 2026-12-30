import Conjectures.FinelyOpenFinitePaths.Flow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The occupation measure of the gradient flow
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian Gradient

namespace FinelyOpenFinitePaths

variable {n : ℕ} {U κ : Eu n → ℝ}

lemma norm_gradient (f : Eu n → ℝ) (y : Eu n) : ‖∇ f y‖ = ‖fderiv ℝ f y‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

lemma exists_lipschitz_gradient (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U) :
    (∃ K, LipschitzWith K (∇ U)) ∧ ∃ C : ℝ≥0, ∀ z, ‖∇ U z‖ ≤ C := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  constructor
  · obtain ⟨K, hK⟩ := h1.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) one_ne_zero
    refine ⟨K, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [gradient, gradient, LinearIsometryEquiv.dist_map]
    exact hK.dist_le_mul a b
  · obtain ⟨C, hC⟩ := h1.continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
    refine ⟨C.toNNReal, fun z => ?_⟩
    rw [norm_gradient]
    exact (hC z).trans (Real.le_coe_toNNReal C)

lemma gradient_eq_zero {z : Eu n} (hz : z ∉ tsupport U) : ∇ U z = 0 := by
  have : fderiv ℝ U z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hz (tsupport_fderiv_subset ℝ h)
  rw [gradient, this, map_zero]

/-- Integration by parts against the gradient field. -/
lemma integral_transport (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U) (hκ : Continuous κ)
    {g : Eu n → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (hgc : HasCompactSupport g) :
    ∫ z, (fderiv ℝ g z (∇ U z) - κ z * g z) = -∫ z, g z * (Δ U z + κ z) := by
  have hpd : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ U y (ev i)) := fun i =>
    (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpc : ∀ i, HasCompactSupport (fun y => fderiv ℝ U y (ev i)) := fun i =>
    hc.fderiv_apply ℝ (ev i)
  have h1 : ∀ i, ∫ z, lineDeriv ℝ g z (ev i) * fderiv ℝ U z (ev i) =
      -∫ z, g z * fderiv ℝ (fun y => fderiv ℝ U y (ev i)) z (ev i) := by
    intro i
    obtain ⟨D, hD⟩ := (hpd i).lipschitzWith_of_hasCompactSupport (hpc i) one_ne_zero
    rw [hg.integral_lineDeriv_mul_eq hD (hpc i), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [(((hpd i).differentiable one_ne_zero) z).lineDeriv_eq_fderiv, map_neg]
    ring
  have hI1 : ∀ i, Integrable fun z => lineDeriv ℝ g z (ev i) * fderiv ℝ U z (ev i) := by
    intro i
    have h2 := (hpd i).continuous.integrable_of_hasCompactSupport (hpc i) (μ := volume)
    refine h2.bdd_mul (c := L * ‖(ev i : Eu n)‖) (stronglyMeasurable_lineDeriv
      hg.continuous).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    exact norm_lineDeriv_le_of_lipschitz ℝ hg
  have hI2 : ∀ i, Integrable fun z => g z * fderiv ℝ (fun y => fderiv ℝ U y (ev i)) z (ev i) :=
    fun i => (hg.continuous.mul (((hpd i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hgc.mul_right
  have hI3 : Integrable fun z => κ z * g z :=
    (hκ.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have h2 : (fun z => fderiv ℝ g z (∇ U z) - κ z * g z) =ᵐ[volume]
      fun z => (∑ i, lineDeriv ℝ g z (ev i) * fderiv ℝ U z (ev i)) - κ z * g z := by
    filter_upwards [hg.ae_differentiableAt] with z hz
    rw [clm_eq_sum (fderiv ℝ g z) (∇ U z)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [gradient_apply, hz.lineDeriv_eq_fderiv, mul_comm]
  rw [integral_congr_ae h2, integral_sub (integrable_finsetSum _ fun i _ => hI1 i) hI3,
    integral_finsetSum _ fun i _ => hI1 i]
  simp_rw [h1, mul_add, lap_eq_sum hU.contDiffAt, Finset.mul_sum]
  rw [integral_add (integrable_finsetSum _ fun i _ => hI2 i) (by simpa [mul_comm] using hI3),
    integral_finsetSum _ fun i _ => hI2 i, Finset.sum_neg_distrib]
  simp_rw [mul_comm (κ _)]
  ring

section main
variable {Φ : Eu n → ℝ → Eu n}

/-- The derivative of the integral of a function transported by the killed flow. -/
lemma hasDerivWithinAt_integral_killed (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U)
    {D D' : ℝ≥0} (hκ : LipschitzWith D κ) (hκc : HasCompactSupport κ) (hκ0 : ∀ z, 0 ≤ κ z)
    (hΦ : IsFlow (∇ U) Φ) {ψ : Eu n → ℝ} (hψ : LipschitzWith D' ψ) (hψc : HasCompactSupport ψ)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun s => ∫ z, killed Φ κ ψ s z)
      (-∫ z, killed Φ κ ψ s z * (Δ U z + κ z)) (Ici s) s := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := exists_lipschitz_gradient hU hc
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨M', hM'⟩ := hκ.continuous.bounded_above_of_compact_support hκc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  set g := killed Φ κ ψ s with hg
  obtain ⟨L, hL⟩ := lipschitz_killed hΦ hK hκ hψ hκ0 hs hM
  set B := tsupport U ∪ tsupport ψ with hB
  have hBc : IsCompact B := hc.isCompact.union hψc.isCompact
  have hoff : ∀ z ∉ B, ∀ r, killed Φ κ ψ r z = 0 := fun z hz r =>
    killed_eq_zero hΦ hK (gradient_eq_zero fun h => hz (Or.inl h))
      (image_eq_zero_of_notMem_tsupport fun h => hz (Or.inr h)) r
  have hkc : ∀ r, HasCompactSupport (killed Φ κ ψ r) := fun r =>
    HasCompactSupport.intro hBc fun z hz => hoff z hz r
  have hint : ∀ r, 0 ≤ r → Integrable (killed Φ κ ψ r) := fun r hr => by
    obtain ⟨L, hL⟩ := lipschitz_killed hΦ hK hκ hψ hκ0 hr hM
    exact hL.continuous.integrable_of_hasCompactSupport (hkc r)
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp),
    ← integral_transport hU hc hκ.continuous hL (hkc s)]
  have hG : ∀ t z, killed Φ κ ψ t z =
      g (Φ z (t - s)) * Real.exp (-∫ r in (0 : ℝ)..(t - s), κ (Φ z r)) := fun t z => by
    rw [hg, ← killed_add hΦ hK hκ.continuous, sub_add_cancel]
  have hslope : (slope (fun s => ∫ z, killed Φ κ ψ s z) s) =ᶠ[𝓝[>] s]
      fun t => ∫ z, (t - s)⁻¹ * (killed Φ κ ψ t z - g z) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, integral_const_mul, integral_sub (hint t (hs.trans (le_of_lt ht)))
      (hint s hs), div_eq_inv_mul]
  refine Tendsto.congr' hslope.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => B.indicator (fun _ => L * C + M * M') z) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hint t (hs.trans (le_of_lt ht))).sub (hint s hs)).aestronglyMeasurable.const_mul _
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Eventually.of_forall fun z => ?_
    have ht' : 0 < t - s := sub_pos.2 ht
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 ht'.le),
        inv_mul_le_iff₀ ht', Real.norm_eq_abs, hG t z]
      set a := ∫ r in (0 : ℝ)..(t - s), κ (Φ z r) with ha
      have ha0 : 0 ≤ a := intervalIntegral.integral_nonneg ht'.le fun r _ => hκ0 _
      have ha1 : a ≤ M' * (t - s) := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t - s)
          (f := fun r => κ (Φ z r)) (C := M') fun r _ => hM' _
        rw [sub_zero, abs_of_pos ht'] at this
        exact (le_abs_self _).trans this
      have h1 : |g (Φ z (t - s)) - g z| ≤ L * (C * (t - s)) := by
        have h2 := hL.dist_le_mul (Φ z (t - s)) z
        rw [Real.dist_eq] at h2
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        have h3 := (hΦ.lipschitz_right hC z).dist_le_mul (t - s) 0
        rwa [hΦ.zero, Real.dist_eq, sub_zero, abs_of_pos ht'] at h3
      have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 : 1 - Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
      have h4 : |g z| ≤ M := abs_killed_le hκ0 hs hM z
      calc |g (Φ z (t - s)) * Real.exp (-a) - g z| =
            |(g (Φ z (t - s)) - g z) * Real.exp (-a) - g z * (1 - Real.exp (-a))| := by
            congr 1; ring
        _ ≤ |g (Φ z (t - s)) - g z| * Real.exp (-a) + |g z| * (1 - Real.exp (-a)) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.2 h2)]
        _ ≤ L * (C * (t - s)) * 1 + M * (M' * (t - s)) := by
            gcongr
            exact h3.trans ha1
        _ = _ := by ring
    · rw [indicator_of_notMem hz, hoff z hz, hg, hoff z hz]; simp
  · rw [integrable_indicator_iff hBc.measurableSet]
    exact integrableOn_const hBc.measure_lt_top.ne
  · filter_upwards [hL.ae_differentiableAt] with z hz
    have h1 := (hasDerivAt_killed hΦ hκ.continuous hz).tendsto_slope_zero_right
    have h2 : Tendsto (fun t => t - s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t => t - s) (𝓝 s) (𝓝 (s - s)) := (continuous_sub_right s).tendsto s
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (mem_Ioi.1 ht)
    refine (h1.comp h2).congr fun t => ?_
    simp only [Function.comp, zero_add, hG t z, hΦ.zero, intervalIntegral.integral_same, neg_zero,
      Real.exp_zero, mul_one, smul_eq_mul]
    rfl

/-- The killed flow with starting density `σ = ΔU + κ` has an occupation density of at most `1`:
the version for Lipschitz functions. -/
lemma integral_killed_le (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U)
    {D D' : ℝ≥0} (hκ : LipschitzWith D κ) (hκc : HasCompactSupport κ) (hκ0 : ∀ z, 0 ≤ κ z)
    (hΦ : IsFlow (∇ U) Φ) {ψ : Eu n → ℝ} (hψ : LipschitzWith D' ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun s => ∫ z, killed Φ κ ψ s z * (Δ U z + κ z)) (Icc 0 T) ∧
    ∫ s in (0 : ℝ)..T, ∫ z, killed Φ κ ψ s z * (Δ U z + κ z) ≤ ∫ z, ψ z := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := exists_lipschitz_gradient hU hc
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  set σ := fun z => Δ U z + κ z with hσ
  have hσc : Continuous σ := (continuous_lap hU).add hκ.continuous
  set B := tsupport U ∪ tsupport ψ with hB
  have hBc : IsCompact B := hc.isCompact.union hψc.isCompact
  have hoff : ∀ z ∉ B, ∀ r, killed Φ κ ψ r z = 0 := fun z hz r =>
    killed_eq_zero hΦ hK (gradient_eq_zero fun h => hz (Or.inl h))
      (image_eq_zero_of_notMem_tsupport fun h => hz (Or.inr h)) r
  have hmeas : ∀ r, 0 ≤ r → AEStronglyMeasurable (killed Φ κ ψ r) volume := fun r hr => by
    obtain ⟨L, hL⟩ := lipschitz_killed hΦ hK hκ hψ hκ0 hr hM
    exact hL.continuous.aestronglyMeasurable
  have hcont : ∀ z, Continuous fun r => killed Φ κ ψ r z := fun z => by
    have hc : Continuous fun r => κ (Φ z r) := hκ.continuous.comp (hΦ.continuous_right z)
    exact (hψ.continuous.comp (hΦ.continuous_right z)).mul (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0).neg)
  have hbd : ∀ r, 0 ≤ r → ∀ z, ‖killed Φ κ ψ r z‖ ≤ B.indicator (fun _ => M) z := by
    intro r hr z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]; exact abs_killed_le hκ0 hr hM z
    · rw [indicator_of_notMem hz, hoff z hz, norm_zero]
  have hbi : Integrable (B.indicator fun _ => M) := by
    rw [integrable_indicator_iff hBc.measurableSet]
    exact integrableOn_const hBc.measure_lt_top.ne
  have hI : ContinuousOn (fun s => ∫ z, killed Φ κ ψ s z * σ z) (Icc 0 T) := by
    obtain ⟨M', hM'⟩ := hBc.exists_bound_of_continuousOn hσc.continuousOn
    refine continuousOn_of_dominated (bound := B.indicator fun _ => M * M')
      (fun s hs => (hmeas s hs.1).mul hσc.aestronglyMeasurable)
      (fun s hs => Eventually.of_forall fun z => ?_) ?_
      (Eventually.of_forall fun z => ((hcont z).mul continuous_const).continuousOn)
    · by_cases hz : z ∈ B
      · rw [indicator_of_mem hz, norm_mul]
        exact mul_le_mul (abs_killed_le hκ0 hs.1 hM z) (hM' z hz) (norm_nonneg _)
          ((norm_nonneg _).trans (hM 0))
      · rw [indicator_of_notMem hz, hoff z hz, zero_mul, norm_zero]
    · rw [integrable_indicator_iff hBc.measurableSet]
      exact integrableOn_const hBc.measure_lt_top.ne
  refine ⟨hI, ?_⟩
  have hF : ContinuousOn (fun s => ∫ z, killed Φ κ ψ s z) (Icc 0 T) :=
    continuousOn_of_dominated (fun s hs => hmeas s hs.1)
      (fun s hs => Eventually.of_forall (hbd s hs.1)) hbi
      (Eventually.of_forall fun z => (hcont z).continuousOn)
  have hIi : IntervalIntegrable (fun s => ∫ z, killed Φ κ ψ s z * σ z) volume 0 T :=
    (hI.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hP : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, ∫ z, killed Φ κ ψ r z * σ z) (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive_interval (by rw [uIcc_of_le hT]; exact
      hI.integrableOn_Icc) |>.mono (by rw [uIcc_of_le hT])
  have key := constant_of_has_deriv_right_zero (hF.add hP) (fun s hs => by
    have h1 := hasDerivWithinAt_integral_killed hU hc hκ hκc hκ0 hΦ hψ hψc hs.1
    have h2 : HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, ∫ z, killed Φ κ ψ r z * σ z)
        (∫ z, killed Φ κ ψ s z * σ z) (Ici s) s := by
      have hsT : Icc s T ∈ 𝓝[≥] s := Icc_mem_nhdsGE hs.2
      refine intervalIntegral.integral_hasDerivWithinAt_right
        (hIi.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hs.2.le))
        (t := Ioi s) ?_ ?_
      · refine ⟨Icc s T, nhdsWithin_mono _ Ioi_subset_Ici_self hsT, ?_⟩
        exact (hI.mono (Icc_subset_Icc hs.1 le_rfl)).aestronglyMeasurable measurableSet_Icc
      · exact ((hI s ⟨hs.1, hs.2.le⟩).mono (Icc_subset_Icc hs.1 le_rfl)).mono_of_mem_nhdsWithin
          (nhdsWithin_mono _ Ioi_subset_Ici_self hsT)
    exact (h1.add h2).congr_deriv (neg_add_cancel _)) T (right_mem_Icc.2 hT)
  simp only [Pi.add_apply, intervalIntegral.integral_same, add_zero] at key
  have h0 : ∫ z, killed Φ κ ψ 0 z = ∫ z, ψ z :=
    integral_congr_ae (Eventually.of_forall fun z => killed_zero hΦ z)
  have h1 : 0 ≤ ∫ z, killed Φ κ ψ T z := integral_nonneg fun z => killed_nonneg hψ0 T z
  linarith

/-- A measure whose integrals of Lipschitz functions of compact support are at most those of the
volume is at most the volume. -/
lemma measure_le_volume {m : Measure (Eu n)}
    (h : ∀ (ψ : Eu n → ℝ) (L : ℝ≥0), LipschitzWith L ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∫⁻ z, ENNReal.ofReal (ψ z) ∂m ≤ ∫⁻ z, ENNReal.ofReal (ψ z)) : m ≤ volume := by
  have hK : ∀ A O : Set (Eu n), IsCompact A → IsOpen O → A ⊆ O → m A ≤ volume O := by
    intro A O hA hO hAO
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨δ, hδ, hsub⟩ := hA.exists_cthickening_subset_open hO hAO
    set f : Eu n → ℝ := fun z => max (1 - infDist z A / δ) 0 with hf
    have hL : LipschitzWith (Real.toNNReal (1 / δ)) f := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      have h1 := (lipschitz_infDist_pt A).dist_le_mul a b
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
      have h2 : |f a - f b| ≤ |(1 - infDist a A / δ) - (1 - infDist b A / δ)| := by
        simpa using abs_max_sub_max_le_abs (1 - infDist a A / δ) (1 - infDist b A / δ) 0
      refine h2.trans ?_
      rw [show (1 - infDist a A / δ) - (1 - infDist b A / δ) =
        1 / δ * -(infDist a A - infDist b A) by ring, abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hfz : ∀ z ∉ cthickening δ A, f z = 0 := by
      intro z hz
      refine max_eq_right ?_
      have h1 : δ < infDist z A := by
        by_contra! h
        exact hz (mem_cthickening_of_dist_le z _ δ A
          (hA.exists_infDist_eq_dist hne z).choose_spec.1
          (by rw [← (hA.exists_infDist_eq_dist hne z).choose_spec.2]; exact h))
      rw [sub_nonpos, le_div_iff₀ hδ]; linarith
    have hfr : HasCompactSupport f := HasCompactSupport.intro hA.cthickening hfz
    have hfO : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z => ⟨le_max_right _ _, max_le (by
      have := div_nonneg (infDist_nonneg (x := z) (s := A)) hδ.le
      linarith) zero_le_one⟩
    calc m A = ∫⁻ z, A.indicator 1 z ∂m := (lintegral_indicator_one hA.measurableSet).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂m := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ A
          · rw [indicator_of_mem hz, show f z = 1 by simp [hf, infDist_zero_of_mem hz]]; simp
          · rw [indicator_of_notMem hz]; exact zero_le
      _ ≤ ∫⁻ z, ENNReal.ofReal (f z) := h f _ hL hfr fun z => (hfO z).1
      _ ≤ ∫⁻ z, O.indicator 1 z := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ O
          · rw [indicator_of_mem hz]; exact ENNReal.ofReal_le_one.2 (hfO z).2
          · rw [indicator_of_notMem hz, hfz z fun h => hz (hsub h)]; simp
      _ = volume O := lintegral_indicator_one hO.measurableSet
  have hOp : ∀ O : Set (Eu n), IsOpen O → m O ≤ volume O := by
    intro O hO
    obtain ⟨F, hF, hFs, hFu, hFm⟩ := hO.exists_iUnion_isClosed
    have h1 : O = ⋃ k : ℕ, F k ∩ closedBall 0 k := by
      ext z
      simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
      constructor
      · intro hz
        rw [← hFu] at hz
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        obtain ⟨j, hj⟩ := exists_nat_ge ‖z‖
        exact ⟨max i j, hFm (le_max_left i j) hi, hj.trans (by exact_mod_cast le_max_right i j)⟩
      · rintro ⟨k, hk, -⟩; exact hFs k hk
    have hm : Monotone fun k : ℕ => F k ∩ closedBall (0 : Eu n) k := fun a b hab =>
      inter_subset_inter (hFm hab) (closedBall_subset_closedBall (by exact_mod_cast hab))
    conv_lhs => rw [h1]
    rw [hm.measure_iUnion]
    exact iSup_le fun k => hK _ _ ((isCompact_closedBall _ _).inter_left (hF k)) hO
      (inter_subset_left.trans (hFs k))
  refine Measure.le_iff.2 fun A _ => ?_
  rw [A.measure_eq_iInf_isOpen volume]
  exact le_iInf₂ fun O hAO => le_iInf fun hO => (measure_mono hAO).trans (hOp O hO)

/-- The probability of not being killed before the time `q.2`. -/
noncomputable def weight (Φ : Eu n → ℝ → Eu n) (κ : Eu n → ℝ) (q : Eu n × ℝ) : ℝ :=
  Real.exp (-∫ r in (0 : ℝ)..q.2, κ (Φ q.1 |r|))

lemma weight_eq (z : Eu n) {s : ℝ} (hs : 0 < s) :
    weight Φ κ (z, s) = Real.exp (-∫ r in (0 : ℝ)..s, κ (Φ z r)) := by
  simp only [weight]
  congr 2
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hs.le] at hr
  simp only [abs_of_nonneg hr.1]

lemma weight_eq_one {A : Set (Eu n)} (hA : ∀ z ∉ A, κ z = 0) {z : Eu n} {s : ℝ} (hs : 0 < s)
    (h : ∀ r ∈ Icc 0 s, Φ z r ∉ A) : weight Φ κ (z, s) = 1 := by
  rw [weight_eq z hs, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro r hr
    rw [uIcc_of_le hs.le] at hr
    exact hA _ (h r hr)

/-- The occupation bound for the killed flow. -/
theorem occupation_killed (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U)
    {D : ℝ≥0} (hκ : LipschitzWith D κ) (hκc : HasCompactSupport κ) (hκ0 : ∀ z, 0 ≤ κ z)
    (hσ0 : ∀ z, 0 ≤ Δ U z + κ z) (hΦ : IsFlow (∇ U) Φ) {ρ : Eu n → ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable (fun q : Eu n × ℝ =>
      ENNReal.ofReal (weight Φ κ q * (Δ U q.1 + κ q.1)) * ρ (Φ q.1 |q.2|)) ∧
    ∫⁻ z, ∫⁻ s in Ioi 0, ENNReal.ofReal (weight Φ κ (z, s) * (Δ U z + κ z)) * ρ (Φ z |s|) ≤
      ∫⁻ z, ρ z := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := exists_lipschitz_gradient hU hc
  set σ := fun z => Δ U z + κ z with hσ
  have hσc : Continuous σ := (continuous_lap hU).add hκ.continuous
  have hjoint := hΦ.continuous_joint hK hC
  set w : Eu n × ℝ → ℝ := weight Φ κ with hwdef
  have hw : Continuous w := by
    refine Real.continuous_exp.comp (Continuous.neg ?_)
    have h1 : Continuous (Function.uncurry fun (z : Eu n) (r : ℝ) => κ (Φ z |r|)) :=
      hκ.continuous.comp hjoint
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := 0) h1)
  let μ : Measure (Eu n × ℝ) := ((volume : Measure (Eu n)).prod (volume.restrict (Ioi 0))).withDensity
    fun q => ENNReal.ofReal (w q * σ q.1)
  have hdm : Measurable fun q : Eu n × ℝ => ENNReal.ofReal (w q * σ q.1) :=
    ENNReal.measurable_ofReal.comp (hw.mul (hσc.comp continuous_fst)).measurable
  let m : Measure (Eu n) := μ.map fun q => Φ q.1 |q.2|
  have hmint : ∀ f : Eu n → ℝ≥0∞, Measurable f → ∫⁻ z, f z ∂m =
      ∫⁻ q, ENNReal.ofReal (w q * σ q.1) * f (Φ q.1 |q.2|)
        ∂((volume : Measure (Eu n)).prod (volume.restrict (Ioi 0))) := by
    intro f hf
    rw [lintegral_map hf hjoint.measurable]
    exact lintegral_withDensity_eq_lintegral_mul _ hdm (hf.comp hjoint.measurable)
  have hprod : ∀ f : Eu n → ℝ≥0∞, Measurable f → Measurable fun q : Eu n × ℝ =>
      ENNReal.ofReal (w q * σ q.1) * f (Φ q.1 |q.2|) := fun f hf =>
    hdm.mul (hf.comp hjoint.measurable)
  have hm : m ≤ volume := by
    refine measure_le_volume fun ψ L hψ hψc hψ0 => ?_
    have hψm : Measurable fun z => ENNReal.ofReal (ψ z) :=
      ENNReal.measurable_ofReal.comp hψ.continuous.measurable
    rw [hmint _ hψm, lintegral_prod_symm' _ (hprod _ hψm)]
    have hun : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (0 : ℝ) k := by
      ext s
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun h => (exists_nat_ge s).imp fun k hk => ⟨h, hk⟩, fun ⟨k, hk⟩ => hk.1⟩
    rw [hun, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun a b hab =>
      Ioc_subset_Ioc_right (by exact_mod_cast hab))]
    refine iSup_le fun k => ?_
    obtain ⟨h1, h2⟩ := integral_killed_le hU hc hκ hκc hκ0 hΦ hψ hψc hψ0 (Nat.cast_nonneg k)
    obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    have hkc : ∀ r, HasCompactSupport (killed Φ κ ψ r) := fun r =>
      HasCompactSupport.intro (hc.isCompact.union hψc.isCompact) fun z hz =>
        killed_eq_zero hΦ hK (gradient_eq_zero fun h => hz (Or.inl h))
          (image_eq_zero_of_notMem_tsupport fun h => hz (Or.inr h)) r
    calc _ = ∫⁻ s in Ioc (0 : ℝ) k, ENNReal.ofReal (∫ z, killed Φ κ ψ s z * σ z) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          obtain ⟨L', hL'⟩ := lipschitz_killed hΦ hK hκ hψ hκ0 hs.1.le hM
          simp only
          have hki : Integrable fun z => killed Φ κ ψ s z * σ z :=
            (hL'.continuous.mul hσc).integrable_of_hasCompactSupport (hkc s).mul_right
          rw [ofReal_integral_eq_lintegral_ofReal hki
            (Eventually.of_forall fun z => mul_nonneg (killed_nonneg hψ0 s z) (hσ0 z))]
          refine lintegral_congr fun z => ?_
          rw [hwdef, weight_eq z hs.1, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hσ0 z)),
            abs_of_pos hs.1, killed]
          congr 1; ring
      _ = ENNReal.ofReal (∫ s in (0 : ℝ)..k, ∫ z, killed Φ κ ψ s z * σ z) := by
          rw [intervalIntegral.integral_of_le (Nat.cast_nonneg k), ofReal_integral_eq_lintegral_ofReal
            (h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
          exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
            integral_nonneg fun z => mul_nonneg (killed_nonneg hψ0 s z) (hσ0 z))
      _ ≤ ENNReal.ofReal (∫ z, ψ z) := ENNReal.ofReal_le_ofReal h2
      _ = _ := ofReal_integral_eq_lintegral_ofReal (hψ.continuous.integrable_of_hasCompactSupport hψc)
          (Eventually.of_forall hψ0)
  refine ⟨hprod ρ hρ, le_trans (le_of_eq ?_) (lintegral_mono' hm (le_refl ρ))⟩
  rw [hmint ρ hρ, lintegral_prod _ (hprod ρ hρ).aemeasurable]

/-- **The occupation bound.** Points with density `σ = ΔU + κ` that move with velocity `∇U` and are
stopped when they reach the closed set `A` that carries `κ` spend in each set a mean time of at most
its volume. -/
theorem occupation_le (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U)
    {D : ℝ≥0} (hκ : LipschitzWith D κ) (hκc : HasCompactSupport κ) (hκ0 : ∀ z, 0 ≤ κ z)
    (hσ0 : ∀ z, 0 ≤ Δ U z + κ z) (hΦ : IsFlow (∇ U) Φ) {A : Set (Eu n)} (hA : ∀ z ∉ A, κ z = 0)
    {ρ : Eu n → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z, ENNReal.ofReal (Δ U z + κ z) *
      ∫⁻ s in {s | 0 < s ∧ ∀ r ∈ Icc 0 s, Φ z r ∉ A}, ρ (Φ z s) ≤ ∫⁻ z, ρ z := by
  refine le_trans ?_ (occupation_killed hU hc hκ hκc hκ0 hσ0 hΦ hρ).2
  refine lintegral_mono fun z => ?_
  have hN : MeasurableSet {s | 0 < s ∧ ∀ r ∈ Icc 0 s, Φ z r ∉ A} := by
    refine OrdConnected.measurableSet ⟨fun a ha b hb s hs => ⟨ha.1.trans_le hs.1, fun r hr => ?_⟩⟩
    exact hb.2 r ⟨hr.1, hr.2.trans hs.2⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_of_eq ?_) (lintegral_mono_set (fun s hs => hs.1 :
    {s | 0 < s ∧ ∀ r ∈ Icc 0 s, Φ z r ∉ A} ⊆ Ioi 0))
  refine setLIntegral_congr_fun hN fun s hs => ?_
  rw [weight_eq_one hA hs.1 hs.2, abs_of_pos hs.1, one_mul]

/-- Almost every point with density `σ` reaches `A` in finite time. -/
theorem ae_reaches (hU : ContDiff ℝ 2 U) (hc : HasCompactSupport U)
    {D : ℝ≥0} (hκ : LipschitzWith D κ) (hκc : HasCompactSupport κ) (hκ0 : ∀ z, 0 ≤ κ z)
    (hσ0 : ∀ z, 0 ≤ Δ U z + κ z) (hΦ : IsFlow (∇ U) Φ) {A : Set (Eu n)} (hA : ∀ z ∉ A, κ z = 0) :
    ∀ᵐ z ∂volume.withDensity (fun z => ENNReal.ofReal (Δ U z + κ z)), ∃ s, 0 ≤ s ∧ Φ z s ∈ A := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := exists_lipschitz_gradient hU hc
  have hσc : Continuous fun z => Δ U z + κ z := (continuous_lap hU).add hκ.continuous
  have hdm : Measurable fun z => ENNReal.ofReal (Δ U z + κ z) :=
    ENNReal.measurable_ofReal.comp hσc.measurable
  rw [ae_withDensity_iff hdm]
  obtain ⟨h0, h1⟩ := occupation_killed hU hc hκ hκc hκ0 hσ0 hΦ (ρ := (tsupport U).indicator 1)
    (measurable_one.indicator (isClosed_tsupport U).measurableSet)
  rw [lintegral_indicator_one (isClosed_tsupport U).measurableSet] at h1
  have hfin := ae_lt_top (h0.lintegral_prod_right (ν := volume.restrict (Ioi (0 : ℝ))))
    (h1.trans_lt hc.isCompact.measure_lt_top).ne
  filter_upwards [hfin] with z hz' hz
  by_contra hno
  refine absurd hz' (not_lt.2 (top_le_iff.2 ?_))
  push Not at hno
  have hzU : z ∈ tsupport U := by
    by_contra h
    refine hz ?_
    have h2 : Δ U z = 0 := by
      rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 h)).eq_of_nhds]
      exact congrFun laplacian_const z
    have h3 : κ z = 0 := hA z (by simpa [hΦ.zero] using hno 0 le_rfl)
    rw [h2, h3]; simp
  have hstay : ∀ s, Φ z s ∈ tsupport U := by
    intro s
    by_contra h
    have := hΦ.const_of_zero hK (gradient_eq_zero h) 0
    rw [hΦ.zero] at this
    exact h (this ▸ hzU)
  have hcg : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (weight Φ κ (z, s) * (Δ U z + κ z)) *
      (tsupport U).indicator 1 (Φ z |s|) = ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal (Δ U z + κ z) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [weight_eq_one hA hs fun r hr => hno r hr.1, indicator_of_mem (hstay _), one_mul,
      Pi.one_apply, mul_one]
  exact hcg.trans (by simp [ENNReal.mul_top hz])

end main

end FinelyOpenFinitePaths
