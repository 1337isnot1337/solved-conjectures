import Conjectures.DiscAlgebraHomeomorphisms.Basic
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniqueness from radial limits on an arc

A bounded holomorphic function in the unit disc whose radial limits vanish almost everywhere on an
arc of positive length is zero.  This is the special case of the theorem of F. and M. Riesz that the
proof needs.  It follows from Cauchy's formula after multiplication by the exponential of a large
multiple of a function whose real part is a Poisson kernel concentrated near the arc.
-/

open Set Filter Topology Metric MeasureTheory Real
open scoped Real

namespace DiscAlgebraHomeomorphisms

theorem eq_zero_of_radial_zero {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ M) {a b : ℝ} (hab : a < b)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo a b →
      Tendsto (fun r : ℝ => u (r * Complex.exp (t * Complex.I))) (𝓝[<] 1) (𝓝 0)) :
    ∀ z ∈ ball (0 : ℂ) 1, u z = 0 := by
  intro w₀ hw₀
  have hπ := Real.pi_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hw₀' : ‖w₀‖ < 1 := mem_ball_zero_iff.1 hw₀
  -- the arc in the shifted angle is `(0, L)`
  set L := min (b - a) π with hL
  have hL0 : 0 < L := lt_min (by linarith) hπ
  have hLπ : L ≤ π := min_le_right _ _
  have hLb : L ≤ b - a := min_le_left _ _
  let e : ℝ → ℂ := fun t => Complex.exp (((t + a : ℝ) : ℂ) * Complex.I)
  have hec : Continuous e := by fun_prop
  have he1 : ∀ t, ‖e t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  set η := e (L / 2) with hη
  have hη1 : ‖η‖ = 1 := he1 _
  -- distance from the centre of the arc
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ t ∈ Icc L (2 * π), d ≤ ‖e t - η‖ := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (show L ≤ 2 * π by linarith)) ((hec.sub continuous_const).norm.continuousOn
        (s := Icc L (2 * π)))
    refine ⟨‖e t₀ - η‖, norm_pos_iff.2 fun h0 => ?_, fun t ht => hmin ht⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (sub_eq_zero.1 h0)
    have hk' : (((t₀ + a : ℝ) : ℂ)) * Complex.I = ((L / 2 + a + k * (2 * π) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    have hk2 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk')
    have h1 : 0 < (k : ℝ) * (2 * π) := by linarith [ht₀.1]
    have h2 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [ht₀.2]
    have h3 : (0 : ℝ) < k := pos_of_mul_pos_left h1 (by positivity)
    have h4 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h2 (by positivity)
    have h5 : 0 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    omega
  set s := (1 - ‖w₀‖ ^ 2) / 18 with hs
  have hs0 : 0 < s := by
    have : ‖w₀‖ ^ 2 < 1 := by nlinarith [norm_nonneg w₀]
    rw [hs]; linarith
  set R := 1 + min 1 (s * d ^ 2 / 3) with hR
  have hR1 : 1 < R := by
    have : 0 < min 1 (s * d ^ 2 / 3) := lt_min one_pos (by positivity)
    linarith
  have hR2 : R ≤ 2 := by have := min_le_left 1 (s * d ^ 2 / 3); linarith
  have hRs : R ^ 2 - 1 ≤ s * d ^ 2 := by
    have h1 := min_le_right 1 (s * d ^ 2 / 3)
    have h2 : R - 1 ≤ s * d ^ 2 / 3 := by linarith
    nlinarith
  have hRη : ‖(R * η : ℂ)‖ = R := by
    rw [norm_mul, hη1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  let q : ℂ → ℂ := fun w => herglotzRieszKernel 0 w (R * η)
  have hden : ∀ w : ℂ, ‖w‖ ≤ 1 → R - 1 ≤ ‖(R * η : ℂ) - w‖ := fun w hw => by
    have := norm_sub_norm_le (R * η : ℂ) w
    rw [hRη] at this; linarith
  have hden0 : ∀ w : ℂ, ‖w‖ ≤ 1 → (R * η : ℂ) - w ≠ 0 := fun w hw =>
    norm_pos_iff.1 (by linarith [hden w hw])
  have hqe : ∀ w, q w = (R * η + w) / (R * η - w) := fun w => by
    simp only [q, herglotzRieszKernel_def, sub_zero]
  have hqre : ∀ w, (q w).re = (R ^ 2 - ‖w‖ ^ 2) / ‖(R * η : ℂ) - w‖ ^ 2 := fun w => by
    have h1 := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w)) (R * η)
    simp only [poissonKernel_def, sub_zero, hRη] at h1
    exact h1.symm
  have hqA : InDiscAlgebra q := by
    have e1 : q = fun w => (R * η + w) / (R * η - w) := funext hqe
    rw [e1]
    refine inDiscAlgebra_iff.2 ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have := hden0 w (mem_ball_zero_iff.1 hw).le
      fun_prop (disch := exact this)
    · have := hden0 w (mem_closedBall_zero_iff.1 hw)
      fun_prop (disch := exact this)
  have hq0 : 2 * s ≤ (q w₀).re := by
    rw [hqre, le_div_iff₀ (pow_pos (norm_pos_iff.2 (hden0 w₀ hw₀'.le)) 2)]
    have h1 : ‖(R * η : ℂ) - w₀‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [hRη]; linarith)
    have h2 : ‖(R * η : ℂ) - w₀‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg ((R * η : ℂ) - w₀)]
    have h3 : 2 * s * ‖(R * η : ℂ) - w₀‖ ^ 2 ≤ 2 * s * 9 := by gcongr
    have h4 : 2 * s * 9 = 1 - ‖w₀‖ ^ 2 := by rw [hs]; ring
    nlinarith
  set D := 3 / (R - 1) with hD
  have hR1' : 0 < R - 1 := by linarith
  have hqD : ∀ w, ‖w‖ ≤ 1 → (q w).re ≤ D := fun w hw => by
    refine (Complex.re_le_norm _).trans ?_
    rw [hqe, norm_div, hD]
    refine div_le_div₀ (by norm_num) ((norm_add_le _ _).trans (by rw [hRη]; linarith)) hR1'
      (hden w hw)
  have hqs : ∀ t ∈ Icc L (2 * π), (q (e t)).re ≤ s := fun t ht => by
    have h1 : ‖e t - η‖ ≤ ‖(R * η : ℂ) - e t‖ := by
      have h2 : ((e t) * (starRingEnd ℂ) η).re ≤ 1 := (Complex.re_le_norm _).trans (by
        rw [norm_mul, RCLike.norm_conj, he1, hη1, one_mul])
      have h3 : (η * (starRingEnd ℂ) η).re = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hη1]; simp
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h4 := he1 t
      have e1 : ‖e t - η‖ ^ 2 = 2 - 2 * ((e t) * (starRingEnd ℂ) η).re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, he1, hη1]; ring
      have e2 : ‖(R * η : ℂ) - e t‖ ^ 2 = R ^ 2 + 1 - 2 * R * ((e t) * (starRingEnd ℂ) η).re := by
        rw [norm_sub_rev, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, he1, hRη, map_mul,
          Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]; ring
      rw [e1, e2]; nlinarith
    have h2 : d ≤ ‖(R * η : ℂ) - e t‖ := (hd t ht).trans h1
    rw [hqre, he1, one_pow, div_le_iff₀ (pow_pos (hd0.trans_le h2) 2)]
    calc R ^ 2 - 1 ≤ s * d ^ 2 := hRs
      _ ≤ _ := by gcongr
  set C := 1 / (1 - ‖w₀‖) with hC
  have hC0 : 0 < C := by rw [hC]; exact one_div_pos.2 (by linarith)
  -- the integral over the arc tends to zero
  let J : ℝ → ℝ := fun ρ => ∫ t in (0 : ℝ)..2 * π, (Iio L).indicator (fun t => ‖u (ρ * e t)‖) t
  have hρe : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro ρ hρ z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    nlinarith [hρ.1, hρ.2, norm_nonneg z]
  have hmem : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hJc : ∀ ρ ∈ Ioo (0 : ℝ) 1, Continuous fun t => ‖u (ρ * e t)‖ := fun ρ hρ =>
    (hu.continuousOn.comp_continuous (by fun_prop) fun t => hρe ρ hρ _ (he1 t).le).norm
  have hJ : Tendsto J (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto J (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..2 * π, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [hmem] with ρ hρ
        exact ((hJc ρ hρ).measurable.indicator measurableSet_Iio).aestronglyMeasurable
      · filter_upwards [hmem] with ρ hρ
        refine Eventually.of_forall fun t _ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)]
        by_cases ht : t ∈ Iio L
        · rw [indicator_of_mem ht]; exact hM _ (hρe ρ hρ _ (he1 t).le)
        · rw [indicator_of_notMem ht]; exact hM0
      · have h' := (measurePreserving_add_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae h
        filter_upwards [h'] with t ht ht2
        rw [uIoc_of_le (by positivity)] at ht2
        by_cases htL : t < L
        · have := (ht ⟨by linarith [ht2.1], by linarith⟩).norm
          rw [norm_zero] at this
          refine this.congr fun ρ => ?_
          rw [indicator_of_mem (show t ∈ Iio L from htL)]
        · refine tendsto_const_nhds.congr fun ρ => ?_
          rw [indicator_of_notMem (show t ∉ Iio L from htL)]
    simpa using this
  -- the main estimate
  have key : ∀ K : ℕ, ‖u w₀‖ * Real.exp (K * s) ≤ C * M := by
    intro K
    let B : ℂ → ℂ := fun w => Complex.exp (K * (q w - s))
    have hBn : ∀ w, ‖B w‖ = Real.exp (K * ((q w).re - s)) := fun w => by
      simp only [B, Complex.norm_exp]; congr 1; simp
    have hest : ∀ ρ ∈ Ioo (0 : ℝ) 1, ‖u (ρ * w₀)‖ * Real.exp (K * s) ≤
        (2 * π)⁻¹ * (C * Real.exp (K * (D - s)) * J ρ) + C * M := by
      intro ρ hρ
      let F : ℂ → ℂ := fun z => u (ρ * z) * B z
      have hF : DiffContOnCl ℂ F (ball 0 |1|) := by
        rw [abs_one]
        refine inDiscAlgebra_iff.2 ⟨?_, ?_⟩
        · refine (hu.comp (by fun_prop) fun z hz => hρe ρ hρ z (mem_ball_zero_iff.1 hz).le).mul ?_
          exact ((hqA.differentiableOn.sub_const _).const_mul _).cexp
        · refine (hu.continuousOn.comp (by fun_prop) fun z hz =>
            hρe ρ hρ z (mem_closedBall_zero_iff.1 hz)).mul ?_
          exact (continuousOn_const.mul (hqA.continuousOn.sub continuousOn_const)).cexp
      have hcau := hF.circleAverage_smul_div (w := w₀) (by rw [abs_one]; exact hw₀)
      rw [circleAverage_eq_integral_add a] at hcau
      have hcm : ∀ t, circleMap 0 1 (t + a) = e t := fun t => by
        simp only [circleMap, e]; simp
      simp only [hcm, sub_zero, smul_eq_mul] at hcau
      have hlow : ‖u (ρ * w₀)‖ * Real.exp (K * s) ≤ ‖F w₀‖ := by
        simp only [F, norm_mul, hBn]
        gcongr; linarith
      refine hlow.trans ?_
      rw [← hcau, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpt : ∀ t ∈ Icc 0 (2 * π), ‖e t / (e t - w₀) * F (e t)‖ ≤
          C * Real.exp (K * (D - s)) * (Iio L).indicator (fun t => ‖u (ρ * e t)‖) t + C * M := by
        intro t ht
        have h1 : ‖e t / (e t - w₀)‖ ≤ C := by
          rw [norm_div, he1, hC]
          refine one_div_le_one_div_of_le (by linarith) ?_
          have := norm_sub_norm_le (e t) w₀
          rwa [he1] at this
        rw [norm_mul]
        by_cases htL : t < L
        · rw [indicator_of_mem (show t ∈ Iio L from htL)]
          have h2 : ‖F (e t)‖ ≤ ‖u (ρ * e t)‖ * Real.exp (K * (D - s)) := by
            simp only [F, norm_mul, hBn]
            gcongr; exact hqD _ (he1 t).le
          calc _ ≤ C * (‖u (ρ * e t)‖ * Real.exp (K * (D - s))) := by gcongr
            _ = C * Real.exp (K * (D - s)) * ‖u (ρ * e t)‖ := by ring
            _ ≤ _ := le_add_of_nonneg_right (by positivity)
        · rw [indicator_of_notMem (show t ∉ Iio L from htL), mul_zero, zero_add]
          have h2 : ‖F (e t)‖ ≤ M := by
            simp only [F, norm_mul, hBn]
            have h3 : Real.exp (K * ((q (e t)).re - s)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have := hqs t ⟨not_lt.1 htL, ht.2⟩
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            calc _ ≤ M * 1 := mul_le_mul (hM _ (hρe ρ hρ _ (he1 t).le)) h3 (Real.exp_nonneg _) hM0
              _ = M := mul_one _
          gcongr
      have hint1 : IntervalIntegrable
          ((Iio L).indicator (fun t => ‖u (ρ * e t)‖)) volume 0 (2 * π) := by
        have := (hJc ρ hρ).intervalIntegrable (μ := volume) 0 (2 * π)
        rw [intervalIntegrable_iff] at this ⊢
        exact this.indicator measurableSet_Iio
      have hint2 := (hint1.const_mul (C * Real.exp (K * (D - s)))).add
        (intervalIntegrable_const (c := C * M))
      have hI := intervalIntegral.norm_integral_le_of_norm_le (by positivity)
        ((ae_of_all _ fun t ht => hpt t (Ioc_subset_Icc_self ht))) hint2
      calc _ ≤ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (C * Real.exp (K * (D - s)) *
              (Iio L).indicator (fun t => ‖u (ρ * e t)‖) t + C * M) := by gcongr
        _ = _ := by
          rw [intervalIntegral.integral_add (hint1.const_mul _) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
            sub_zero, mul_add, inv_mul_cancel_left₀ (by positivity)]
    have hl : Tendsto (fun ρ : ℝ => ‖u (ρ * w₀)‖ * Real.exp (K * s)) (𝓝[<] 1)
        (𝓝 (‖u w₀‖ * Real.exp (K * s))) := by
      have hca : ContinuousAt u ((1 : ℝ) * w₀) := by
        rw [Complex.ofReal_one, one_mul]
        exact hu.continuousOn.continuousAt (isOpen_ball.mem_nhds hw₀)
      have h1 : Tendsto (fun ρ : ℝ => u (ρ * w₀)) (𝓝[<] 1) (𝓝 (u ((1 : ℝ) * w₀))) := by
        have h2 : ContinuousAt (fun ρ : ℝ => u (ρ * w₀)) 1 :=
          ContinuousAt.comp (f := fun ρ : ℝ => (ρ : ℂ) * w₀) hca (by fun_prop)
        exact h2.tendsto.mono_left nhdsWithin_le_nhds
      rw [Complex.ofReal_one, one_mul] at h1
      exact h1.norm.mul_const _
    have hr : Tendsto (fun ρ : ℝ => (2 * π)⁻¹ * (C * Real.exp (K * (D - s)) * J ρ) + C * M) (𝓝[<] 1)
        (𝓝 ((2 * π)⁻¹ * (C * Real.exp (K * (D - s)) * 0) + C * M)) :=
      ((hJ.const_mul _).const_mul _).add_const _
    rw [mul_zero, mul_zero, zero_add] at hr
    exact le_of_tendsto_of_tendsto hl hr (hmem.mono hest)
  by_contra hne
  have hpos : 0 < ‖u w₀‖ := norm_pos_iff.2 hne
  obtain ⟨K, hK⟩ := exists_nat_gt (C * M / (‖u w₀‖ * s))
  have h1 := key K
  have h2 : (K : ℝ) * s < Real.exp (K * s) := by linarith [Real.add_one_le_exp (K * s)]
  rw [div_lt_iff₀ (by positivity)] at hK
  have := mul_lt_mul_of_pos_left h2 hpos
  linarith

/-- The special case of continuous boundary values. -/
theorem eq_const_of_const_on_arc {f : ℂ → ℂ} (hf : InDiscAlgebra f) {a b : ℝ} (hab : a < b) {c : ℂ}
    (h : ∀ t ∈ Ioo a b, f (Complex.exp (t * Complex.I)) = c) :
    ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hf.continuousOn.sub continuousOn_const (g := fun _ => c))
  intro z hz
  refine sub_eq_zero.1 (eq_zero_of_radial_zero (u := fun z => f z - c)
    (hf.differentiableOn.sub_const _) (fun z hz => hM z (ball_subset_closedBall hz)) hab
    (ae_of_all _ fun t ht => ?_) z hz)
  have he : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  have h1 := hf.continuousOn _ he
  have h2 : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (t * Complex.I)) (𝓝[<] 1)
      (𝓝[closedBall 0 1] (Complex.exp (t * Complex.I))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (t * Complex.I)) (𝓝 1)
          (𝓝 (((1 : ℝ) : ℂ) * Complex.exp (t * Complex.I))) :=
        Continuous.tendsto (by fun_prop) 1
      rw [Complex.ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2.le
  have h3 := (h1.tendsto.comp h2).sub_const c
  rw [h t ht, sub_self] at h3
  exact h3

end DiscAlgebraHomeomorphisms
