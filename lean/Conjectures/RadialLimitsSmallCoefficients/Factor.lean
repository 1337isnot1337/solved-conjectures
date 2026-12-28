import Conjectures.RadialLimitsSmallCoefficients.CircleMeasure
import Conjectures.RadialLimitsSmallCoefficients.HalfPlane
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# One factor of the product in Lemma 5

For small `h` the function `exp (R ((1 - z) / h) - R (1 / h))`, with `R` from Lemma 4, is replaced by
a polynomial `p` with `p 0 = 1` and small higher coefficients.  At points `ζ` of the circle with
`|1 - ζ| ≥ 2δh` its absolute value is at most `exp (-h/3 + ε bump h ζ) + ϑ`, and along the radii that
end at these points it is at most `exp 19 + ϑ`.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Real

namespace RadialLimitsSmallCoefficients

noncomputable section

/-- The bump `1 / (1 + |ξ|²)` for `ξ = (1 - ζ) / h`. -/
def bump (h : ℝ) (ζ : ℂ) : ℝ := h ^ 2 / (h ^ 2 + ‖1 - ζ‖ ^ 2)

theorem bump_nonneg (h : ℝ) (ζ : ℂ) : 0 ≤ bump h ζ := by unfold bump; positivity

theorem bump_cont {h : ℝ} (h0 : 0 < h) : Continuous (bump h) := by
  unfold bump
  exact Continuous.div (by fun_prop) (by fun_prop) fun ζ => by positivity

/-- A function holomorphic in a disc of radius greater than `1` with value `1` at `0` is uniformly
close on the closed unit disc to a polynomial with value `1` at `0`. -/
theorem exists_poly_near {f : ℂ → ℂ} {ρ : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ)) (f0 : f 0 = 1) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ p : ℂ[X], p.coeff 0 = 1 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z - f z‖ ≤ ϑ := by
  lift ρ to NNReal using by linarith
  have hρ1 : (1 : NNReal) < ρ := by exact_mod_cast hρ
  have hs := hf.hasFPowerSeriesOnBall (zero_lt_one.trans hρ1)
  obtain ⟨r, hr1, hr2⟩ := exists_between hρ1
  have hu := hs.tendstoUniformlyOn (r' := r) (by exact_mod_cast hr2)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := (hu (ϑ / 2) (by positivity)).exists
  set q := cauchyPowerSeries f 0 ρ
  set P : ℂ[X] := ∑ k ∈ Finset.range n, C (q.coeff k) * X ^ k with hP
  have hPe : ∀ z, P.eval z = q.partialSum n z := by
    intro z
    simp only [hP, eval_finsetSum, FormalMultilinearSeries.partialSum, eval_mul, eval_C, eval_pow,
      eval_X, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z - f z‖ < ϑ / 2 := by
    intro z hz
    have := hn z (by rw [mem_ball_zero_iff]; exact hz.trans_lt (by exact_mod_cast hr1))
    rwa [zero_add, dist_comm, dist_eq_norm, ← hPe] at this
  refine ⟨P + C (1 - P.eval 0), ?_, fun z hz => ?_⟩
  · rw [coeff_add, coeff_C_zero, coeff_zero_eq_eval_zero]; ring
  · have h1 := hb z hz
    have h2 := hb 0 (by simp)
    rw [f0] at h2
    have : (P + C (1 - P.eval 0)).eval z - f z = (P.eval z - f z) - (P.eval 0 - 1) := by
      simp; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)

theorem circle_coe_cont : Continuous fun ζ : Circle => (ζ : ℂ) := by fun_prop

theorem circle_sq (ζ : Circle) : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
  have : ‖(ζ : ℂ)‖ ^ 2 = 1 := by simp
  rw [← this, Complex.sq_norm, Complex.normSq_apply]; ring

theorem circle_dist (ζ : Circle) : ‖1 - (ζ : ℂ)‖ ^ 2 = 2 - 2 * (ζ : ℂ).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith [circle_sq ζ]

theorem circle_re_le (ζ : Circle) : (ζ : ℂ).re ≤ 1 := by
  nlinarith [circle_sq ζ, sq_nonneg (ζ : ℂ).im, sq_nonneg ((ζ : ℂ).re - 1)]

/-- Radii that end at distance at least `2δh` from `1` avoid the strip after rescaling. -/
theorem radius_avoids {δ h : ℝ} (hδ0 : 0 < δ) (h0 : 0 < h) (h1 : h ≤ 1 / 20)
    {ζ : Circle} (hζ : 2 * δ * h ≤ ‖1 - (ζ : ℂ)‖) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ ((1 - r * (ζ : ℂ)) / h).re ∧ (1 - r * (ζ : ℂ)) / h ∉ strip δ := by
  have hsq := circle_sq ζ
  have hd := circle_dist ζ
  have hx1 := circle_re_le ζ
  set x := (ζ : ℂ).re
  set y := (ζ : ℂ).im
  have hre : ((1 - r * (ζ : ℂ)) / h).re = (1 - r * x) / h := by simp [x]
  have him : ((1 - r * (ζ : ℂ)) / h).im = -(r * y) / h := by simp [y]
  refine ⟨?_, ?_⟩
  · rw [hre]; apply div_nonneg _ h0.le; nlinarith
  · rintro ⟨a1, a2⟩
    rw [hre, div_lt_iff₀ h0] at a1
    rw [him, abs_div, abs_neg, abs_of_pos h0, div_lt_iff₀ h0] at a2
    have b1 : 9 / 10 < r * x := by linarith
    have hx0 : 0 < x := by
      by_contra hc
      nlinarith [mul_nonneg hr0 (neg_nonneg.2 (not_lt.1 hc))]
    have b2 : 9 / 10 < x := by nlinarith
    have b3 : 9 / 10 < r := by nlinarith
    have b4 : (r * y) ^ 2 < (δ * h) ^ 2 := by
      rw [← sq_abs (r * y)]
      exact pow_lt_pow_left₀ a2 (abs_nonneg _) (by norm_num)
    have b5 : (2 * δ * h) ^ 2 ≤ 2 - 2 * x := by
      rw [← hd]; exact pow_le_pow_left₀ (by positivity) hζ 2
    have b6 : (81 / 100) * y ^ 2 ≤ (r * y) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith

/-- For `ζ ≠ 1` on the circle, the real part of `G ((1 - ζ) / h)` is at most `h / (2 (1 - h))`. -/
theorem re_G_circle {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2) {ζ : Circle} (hζ : 1 - (ζ : ℂ) ≠ 0)
    (ho : OffSeg ((1 - (ζ : ℂ)) / h)) : (G ((1 - (ζ : ℂ)) / h)).re ≤ h / (2 * (1 - h)) := by
  refine re_G_le ho fun σ hσ => ?_
  have hsq := circle_sq ζ
  set x := (ζ : ℂ).re with hx
  set y := (ζ : ℂ).im with hy
  have hx1 := circle_re_le ζ
  have hx2 : 0 < 2 - 2 * x := by
    rw [hx, ← circle_dist ζ]
    have := norm_pos_iff.2 hζ
    positivity
  have n1 : Complex.normSq ((1 - (ζ : ℂ)) / h - σ) =
      ((1 - σ * h) * (2 - 2 * x) + σ ^ 2 * h ^ 2) / h ^ 2 := by
    rw [Complex.normSq_apply]
    have r1 : ((1 - (ζ : ℂ)) / h - σ).re = (1 - x) / h - σ := by simp [hx]
    have r2 : ((1 - (ζ : ℂ)) / h - σ).im = -y / h := by simp [hy]
    rw [r1, r2]; field_simp; linear_combination hsq
  have r1 : ((1 - (ζ : ℂ)) / h - σ).re = (1 - x) / h - σ := by simp [hx]
  rw [Complex.inv_re, n1, r1]
  have hσh : σ * h ≤ h := by nlinarith [hσ.1, hσ.2]
  have q1 : 0 < (1 - σ * h) * (2 - 2 * x) + σ ^ 2 * h ^ 2 := by
    have : 0 < (1 - σ * h) * (2 - 2 * x) := mul_pos (by linarith) hx2
    positivity
  rw [div_div_eq_mul_div, div_le_div_iff₀ q1 (by linarith)]
  have q2 : ((1 - x) / h - σ) * h ^ 2 = (1 - x) * h - σ * h ^ 2 := by field_simp
  rw [q2]
  have q3 : (1 - h) * (2 - 2 * x) ≤ (1 - σ * h) * (2 - 2 * x) + σ ^ 2 * h ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hσh) hx2.le, sq_nonneg (σ * h)]
  have q4 := mul_le_mul_of_nonneg_left q3 h0.le
  have q5 : 0 ≤ σ * h ^ 2 * (1 - h) :=
    mul_nonneg (mul_nonneg hσ.1 (sq_nonneg _)) (by linarith)
  nlinarith

/-- One factor.  The constant `K` depends on `δ` and `ε`, but not on `h` or `ϑ`. -/
theorem exists_factor {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1) (hε0 : 0 < ε) (hε : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 / 20 → ∀ ϑ : ℝ, 0 < ϑ → ϑ ^ 2 ≤ h →
      ∃ p : ℂ[X], p.coeff 0 = 1 ∧
        ∑ i ∈ (p - 1).support, ‖(p - 1).coeff i‖ ^ 2 ≤ K * h ∧
        ∀ ζ : Circle, 2 * δ * h ≤ ‖1 - (ζ : ℂ)‖ →
          ‖p.eval (ζ : ℂ)‖ ≤ Real.exp (-h / 3 + ε * bump h ζ) + ϑ ∧
          ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖p.eval (r * (ζ : ℂ))‖ ≤ Real.exp 19 + ϑ := by
  obtain ⟨T, hT⟩ := lemma4 hδ0 hδ hε0
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z => T.eval z) T.continuous.continuousOn
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 (by simp))
  refine ⟨8 * (c * Real.exp (2 * c)) ^ 2 + 2, by positivity, fun h h0 h1 ϑ hϑ hϑh => ?_⟩
  set v : ℂ → ℂ := fun z => h / (1 + h - z) with hv
  set R : ℂ → ℂ := fun z => v z * T.eval (v z) with hR
  set φ : ℂ → ℂ := fun z => Complex.exp (R z - R 0) with hφ
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  -- the denominator does not vanish
  have hden : ∀ z : ℂ, ‖z‖ ≤ 1 + h / 2 → 1 + (h : ℂ) - z ≠ 0 := by
    intro z hz h2
    have : ‖(1 + h : ℂ)‖ = 1 + h := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [sub_eq_zero.1 h2] at this
    linarith
  have hvR : ∀ z : ℂ, ‖z‖ ≤ 1 → v z = ((1 - z) / h + 1)⁻¹ := by
    intro z hz
    have := hden z (by linarith)
    simp only [hv]
    rw [← one_div, div_add_one hh, one_div, inv_div]; congr 1; ring
  have hdiff : DifferentiableOn ℂ φ (Metric.closedBall 0 (1 + h / 2)) := by
    intro z hz
    have := hden z (mem_closedBall_zero_iff.1 hz)
    have hvd : DifferentiableAt ℂ v z := by
      simp only [hv]; fun_prop (disch := assumption)
    have hRd : DifferentiableAt ℂ R z := hvd.mul (T.differentiable.differentiableAt.comp z hvd)
    exact ((hRd.sub_const _).cexp).differentiableWithinAt
  -- size of `v`
  have hvn : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖v z‖ ^ 2 ≤ bump h z := by
    intro z hz
    have hzre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
    simp only [hv, bump, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  have hb1 : ∀ z : ℂ, bump h z ≤ 1 := fun z => by
    unfold bump; rw [div_le_one (by positivity)]; linarith [sq_nonneg ‖1 - z‖]
  have hv1 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖v z‖ ≤ 1 := fun z hz => by
    have := (hvn z hz).trans (hb1 z)
    nlinarith [norm_nonneg (v z)]
  have hRn : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖R z‖ ≤ c * ‖v z‖ := fun z hz => by
    simp only [hR]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hc _ (mem_closedBall_zero_iff.2 (hv1 z hz))) (norm_nonneg _)
  have hv0 : ‖v 0‖ ^ 2 ≤ h ^ 2 := by
    refine (hvn 0 (by simp)).trans ?_
    unfold bump
    rw [sub_zero, norm_one]
    exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg h])
  set c' := c * Real.exp (2 * c) with hc'
  have hc'0 : 0 ≤ c' := by positivity
  have hφ1 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖φ z - 1‖ ^ 2 ≤ 2 * c' ^ 2 * (bump h z + h ^ 2) := by
    intro z hz
    have a1 : ‖R z - R 0‖ ≤ c * (‖v z‖ + ‖v 0‖) := by
      have := norm_sub_le (R z) (R 0)
      have := hRn z hz
      have := hRn 0 (by simp)
      linarith
    have a2 : ‖R z - R 0‖ ≤ 2 * c := a1.trans (by nlinarith [hv1 z hz, hv1 0 (by simp)])
    have a3 : ‖φ z - 1‖ ≤ ‖R z - R 0‖ * Real.exp ‖R z - R 0‖ := by
      have := Complex.norm_exp_sub_sum_le_norm_mul_exp (R z - R 0) 1
      simpa using this
    have a4 : ‖φ z - 1‖ ≤ c' * (‖v z‖ + ‖v 0‖) := by
      refine a3.trans ?_
      calc _ ≤ (c * (‖v z‖ + ‖v 0‖)) * Real.exp (2 * c) := by gcongr
        _ = _ := by rw [hc']; ring
    calc ‖φ z - 1‖ ^ 2 ≤ (c' * (‖v z‖ + ‖v 0‖)) ^ 2 := by gcongr
      _ ≤ c' ^ 2 * (2 * (‖v z‖ ^ 2 + ‖v 0‖ ^ 2)) := by
          rw [mul_pow]; gcongr; nlinarith [sq_nonneg (‖v z‖ - ‖v 0‖)]
      _ ≤ c' ^ 2 * (2 * (bump h z + h ^ 2)) := by gcongr; exact hvn z hz
      _ = _ := by ring
  -- comparison with `G`
  have hRG : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ ((1 - z) / h).re → (1 - z) / h ∉ strip δ →
      ‖R z - G ((1 - z) / h)‖ ≤ ε * bump h z := by
    intro z hz a1 a2
    have := hT _ a1 a2
    rw [← hvR z hz] at this
    refine this.trans (le_of_eq ?_)
    unfold bump
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
    field_simp
  have hoff : ∀ z : ℂ, 0 ≤ ((1 - z) / h).re → (1 - z) / h ∉ strip δ → OffSeg ((1 - z) / h) :=
    fun z a1 a2 => out_offSeg hδ0 hδ ⟨_, a1, a2⟩
  have h20 : (20 : ℝ) ≤ 1 / h := by rw [le_div_iff₀ h0]; linarith
  have hR0 : h - ε * h ^ 2 ≤ (R 0).re := by
    have e0 : (1 - 0 : ℂ) / h = ((1 / h : ℝ) : ℂ) := by push_cast; ring
    have a1 : 0 ≤ ((1 - 0 : ℂ) / h).re := by rw [e0, Complex.ofReal_re]; positivity
    have a2 : (1 - 0 : ℂ) / h ∉ strip δ := by
      rintro ⟨a, -⟩
      rw [e0, Complex.ofReal_re] at a; linarith
    have b1 := hRG 0 (by simp) a1 a2
    have b2 : h ≤ (G ((1 - 0 : ℂ) / h)).re := by
      refine le_re_G (hoff 0 a1 a2) fun σ hσ => ?_
      rw [e0, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [le_inv_comm₀ h0 (by linarith [hσ.2])]
      rw [← one_div]; linarith [hσ.1]
    have b3 : bump h 0 ≤ h ^ 2 := by
      unfold bump; rw [sub_zero, norm_one]
      exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg h])
    have b4 := (abs_le.1 (Complex.abs_re_le_norm (R 0 - G ((1 - 0 : ℂ) / h)))).1
    rw [Complex.sub_re] at b4
    have := mul_le_mul_of_nonneg_left b3 hε0.le
    linarith
  have hR0' : 0 ≤ (R 0).re := by nlinarith
  have φn : ∀ z, ‖φ z‖ = Real.exp ((R z).re - (R 0).re) := fun z => by
    simp only [hφ]; rw [Complex.norm_exp, Complex.sub_re]
  obtain ⟨p, hp0, hpφ⟩ := exists_poly_near (by linarith : 1 < 1 + h / 2) hdiff
    (by simp [hφ]) hϑ
  refine ⟨p, hp0, ?_, fun ζ hζ => ⟨?_, fun r hr0 hr1 => ?_⟩⟩
  · rw [parseval]
    calc _ ≤ ∫ ζ : Circle, (4 * c' ^ 2 * (h ^ 2 / (h ^ 2 + ‖1 - (ζ : ℂ)‖ ^ 2)) +
          (4 * c' ^ 2 * h ^ 2 + 2 * ϑ ^ 2)) ∂mT := by
          refine integral_mono (integrable_mT ?_) (integrable_mT ?_) fun ζ => ?_
          · exact (((p - 1).continuous.comp circle_coe_cont).norm.pow 2)
          · exact (continuous_const.mul ((bump_cont h0).comp circle_coe_cont)).add
              continuous_const
          · have a1 := hφ1 ζ (by simp)
            have a2 := hpφ ζ (by simp)
            have a3 : (p - 1).eval (ζ : ℂ) = (φ ζ - 1) + (p.eval (ζ : ℂ) - φ ζ) := by simp
            have a4 := norm_add_le (φ ζ - 1) (p.eval (ζ : ℂ) - φ ζ)
            simp only [bump] at a1
            change ‖(p - 1).eval (ζ : ℂ)‖ ^ 2 ≤ _
            rw [a3]
            have a5 : ‖p.eval (ζ : ℂ) - φ ζ‖ ^ 2 ≤ ϑ ^ 2 := by gcongr
            have a6 : ‖(φ ζ - 1) + (p.eval (ζ : ℂ) - φ ζ)‖ ^ 2 ≤
              (‖φ ζ - 1‖ + ‖p.eval (ζ : ℂ) - φ ζ‖) ^ 2 := by gcongr
            nlinarith [sq_nonneg (‖φ ζ - 1‖ - ‖p.eval (ζ : ℂ) - φ ζ‖)]
      _ = 4 * c' ^ 2 * (∫ ζ : Circle, h ^ 2 / (h ^ 2 + ‖1 - (ζ : ℂ)‖ ^ 2) ∂mT) +
          (4 * c' ^ 2 * h ^ 2 + 2 * ϑ ^ 2) := by
          have hbi : Integrable
              (fun ζ : Circle => 4 * c' ^ 2 * (h ^ 2 / (h ^ 2 + ‖1 - (ζ : ℂ)‖ ^ 2))) mT :=
            (integrable_mT ((bump_cont h0).comp circle_coe_cont)).const_mul _
          rw [integral_add hbi (integrable_const _), integral_const_mul, integral_const]
          simp
      _ ≤ 4 * c' ^ 2 * h + (4 * c' ^ 2 * h + 2 * h) := by
          gcongr
          · exact mean_bump_le h0 (by linarith)
          · nlinarith
      _ = _ := by ring
  · have ha := radius_avoids hδ0 h0 h1 hζ zero_le_one le_rfl
    rw [Complex.ofReal_one, one_mul] at ha
    have b1 := hRG ζ (by simp) ha.1 ha.2
    have b2 := re_G_circle h0 (by linarith : h ≤ 1 / 2)
      (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hζ)) (hoff ζ ha.1 ha.2)
    have b3 : h / (2 * (1 - h)) ≤ 10 / 19 * h := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have b4 := (le_abs_self _).trans (Complex.abs_re_le_norm (R ζ - G ((1 - (ζ : ℂ)) / h)))
    rw [Complex.sub_re] at b4
    have b5 : (R ζ).re - (R 0).re ≤ -h / 3 + ε * bump h ζ := by
      have c1 : ε * h ^ 2 ≤ 1 / 20 * h := by nlinarith
      linarith
    have b6 := hpφ ζ (by simp)
    have b7 := norm_add_le (φ ζ) (p.eval (ζ : ℂ) - φ ζ)
    rw [add_sub_cancel, φn] at b7
    linarith [Real.exp_le_exp.2 b5]
  · have ha := radius_avoids hδ0 h0 h1 hζ hr0 hr1
    have hz : ‖(r : ℂ) * ζ‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]; exact hr1
    have b1 := hRG _ hz ha.1 ha.2
    have b2 := G_bound (hoff _ ha.1 ha.2)
    have b4 := (le_abs_self _).trans (Complex.abs_re_le_norm (R (r * ζ)))
    have b5 : ‖R (r * ζ)‖ ≤ 19 := by
      have := norm_add_le (R (r * ζ) - G ((1 - r * (ζ : ℂ)) / h)) (G ((1 - r * (ζ : ℂ)) / h))
      rw [sub_add_cancel] at this
      have := mul_le_mul hε (hb1 (r * ζ)) (bump_nonneg _ _) zero_le_one
      linarith
    have b6 := hpφ _ hz
    have b7 := norm_add_le (φ (r * ζ)) (p.eval (r * (ζ : ℂ)) - φ (r * ζ))
    rw [add_sub_cancel, φn] at b7
    linarith [Real.exp_le_exp.2 (show (R (r * ζ)).re - (R 0).re ≤ 19 by linarith)]

end

end RadialLimitsSmallCoefficients
