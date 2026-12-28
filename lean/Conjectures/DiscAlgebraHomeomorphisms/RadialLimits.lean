import Conjectures.DiscAlgebraHomeomorphisms.Basic
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Radial limits of bounded holomorphic functions

Fatou's theorem: a bounded holomorphic function in the unit disc has a radial limit at almost every
point of the circle.  The proof takes a primitive `G`, which is Lipschitz and so differentiable
almost everywhere along the circle, and estimates the derivative of `G` along a radius by a
Poisson-type kernel.
-/

open Set Filter Topology Metric MeasureTheory Real
open scoped Real

namespace DiscAlgebraHomeomorphisms

/-- The kernel that represents the derivative at `r`. -/
noncomputable def derivKernel (r : ℝ) (z : ℂ) : ℂ := z / (z - r) ^ 2 - z / (1 - r * z) ^ 2

theorem deriv_eq_circleAverage {G : ℂ → ℂ} (hG : InDiscAlgebra G) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : deriv G r = circleAverage (fun z => derivKernel r z * G z) 0 1 := by
  have hGs : ContinuousOn G (sphere 0 1) := hG.continuousOn.mono sphere_subset_closedBall
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  have hne : ∀ z ∈ sphere (0 : ℂ) 1, z - r ≠ 0 := fun z hz h => by
    rw [sub_eq_zero.1 h] at hz
    exact sphere_disjoint_ball.ne_of_mem hz hrb rfl
  have hne' : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - r * z ≠ 0 := fun z hz h => by
    have h1 : (r : ℂ) * z = 1 := (sub_eq_zero.1 h).symm
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_one] at h2
    nlinarith [norm_nonneg z]
  have h1 : circleAverage (fun z => z / (z - r) ^ 2 * G z) 0 1 = deriv G r := by
    have hint : CircleIntegrable G 0 1 := hGs.circleIntegrable zero_le_one
    have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul hint (w := r) (by
      rw [abs_one]; exact fun h => sphere_disjoint_ball.ne_of_mem h hrb rfl)
    have hd2 : HasDerivAt (fun w => (2 * π * Complex.I : ℂ) • G w)
        ((2 * π * Complex.I : ℂ) • deriv G r) r :=
      ((hG.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hrb)).hasDerivAt).fun_const_smul _
    have heq : (fun w => ∮ z in C(0, 1), (z - w)⁻¹ • G z) =ᶠ[𝓝 (r : ℂ)]
        fun w => (2 * π * Complex.I : ℂ) • G w := by
      filter_upwards [isOpen_ball.mem_nhds hrb] with w hw
      exact hG.circleIntegral_sub_inv_smul hw
    have hval := (hd.congr_of_eventuallyEq heq.symm).unique hd2
    rw [circleAverage_eq_circleIntegral one_ne_zero]
    have : (∮ z in C(0, 1), (z - 0)⁻¹ • (z / (z - r) ^ 2 * G z)) =
        ∮ z in C(0, 1), (z - r) ^ (-2 : ℤ) • G z := by
      refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      simp only [smul_eq_mul, sub_zero]
      rw [zpow_neg, zpow_ofNat]
      field_simp
    rw [this, hval, inv_smul_smul₀ Complex.two_pi_I_ne_zero]
  have h2 : circleAverage (fun z => z / (1 - r * z) ^ 2 * G z) 0 1 = 0 := by
    have : DiffContOnCl ℂ (fun z => z / (1 - r * z) ^ 2 * G z) (ball 0 |1|) := by
      rw [abs_one]
      refine inDiscAlgebra_iff.2 ⟨?_, ?_⟩
      · refine DifferentiableOn.mul (fun z hz => ?_) hG.differentiableOn
        have := pow_ne_zero 2 (hne' z (mem_ball_zero_iff.1 hz).le)
        fun_prop (disch := exact this)
      · refine ContinuousOn.mul (fun z hz => ?_) hG.continuousOn
        have := pow_ne_zero 2 (hne' z (mem_closedBall_zero_iff.1 hz))
        fun_prop (disch := exact this)
    rw [this.circleAverage]; simp
  have e : (fun z => derivKernel r z * G z) =
      fun z => z / (z - r) ^ 2 * G z - z / (1 - r * z) ^ 2 * G z := by
    funext z; rw [derivKernel, sub_mul]
  rw [e, circleAverage_fun_sub, h1, h2, sub_zero]
  · refine ContinuousOn.circleIntegrable zero_le_one (ContinuousOn.mul (fun z hz => ?_) hGs)
    have := pow_ne_zero 2 (hne z hz)
    fun_prop (disch := exact this)
  · refine ContinuousOn.circleIntegrable zero_le_one (ContinuousOn.mul (fun z hz => ?_) hGs)
    have := pow_ne_zero 2 (hne' z (mem_sphere_zero_iff_norm.1 hz).le)
    fun_prop (disch := exact this)

theorem norm_one_sub_mul_eq {r : ℝ} {z : ℂ} (hz : ‖z‖ = 1) : ‖1 - r * z‖ = ‖z - r‖ := by
  have h1 : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have : 1 - r * z = z * (starRingEnd ℂ) (z - r) := by
    rw [map_sub, Complex.conj_ofReal, mul_sub, h1]; ring
  rw [this, norm_mul, hz, one_mul, RCLike.norm_conj]

theorem norm_sub_one_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ ≤ 2 * ‖z - r‖ := by
  have h1 : ‖z - 1‖ ≤ ‖z - r‖ + ‖(r : ℂ) - 1‖ := by
    have := norm_add_le (z - r) (r - 1); rwa [sub_add_sub_cancel] at this
  have h2 : ‖(r : ℂ) - 1‖ = 1 - r := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; ring
  have h3 : 1 - r ≤ ‖z - r‖ := by
    have := norm_sub_norm_le z (r : ℂ)
    rwa [hz, Complex.norm_real, Real.norm_of_nonneg hr0.le] at this
  linarith

theorem norm_derivKernel_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖derivKernel r z‖ ≤ 2 * (1 - r ^ 2) * ‖z - 1‖ / ‖z - r‖ ^ 4 := by
  have hpos : 0 < ‖z - r‖ := by
    have := norm_sub_norm_le z (r : ℂ)
    rw [hz, Complex.norm_real, Real.norm_of_nonneg hr0.le] at this; linarith
  have h1 : z - r ≠ 0 := norm_pos_iff.1 hpos
  have h2 : 1 - r * z ≠ 0 := norm_pos_iff.1 (by rw [norm_one_sub_mul_eq hz]; exact hpos)
  have e : derivKernel r z =
      (((1 - r ^ 2 : ℝ) : ℂ) * z * (1 + z) * (1 - z)) / ((z - r) ^ 2 * (1 - r * z) ^ 2) := by
    rw [derivKernel, div_sub_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)]
    congr 1; push_cast; ring
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_one_sub_mul_eq hz, hz, Complex.norm_real, Real.norm_of_nonneg (by nlinarith), mul_one,
    norm_sub_rev 1 z, ← pow_add]
  have : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)
  have h3 : 0 ≤ 1 - r ^ 2 := by nlinarith
  gcongr ?_ / _
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h3) (norm_nonneg (z - 1))
  linarith

/-- If `G` is differentiable at `1` along the circle, then its derivative has a radial limit
there. -/
theorem tendsto_deriv_radial {G : ℂ → ℂ} (hG : InDiscAlgebra G) {a : ℂ}
    (ha : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, ‖z‖ = 1 → ‖z - 1‖ < δ →
      ‖G z - G 1 - a * (z - 1)‖ ≤ ε * ‖z - 1‖) :
    Tendsto (fun r : ℝ => deriv G r) (𝓝[<] 1) (𝓝 a) := by
  let H : ℂ → ℂ := fun z => G z - G 1 - a * (z - 1)
  have hH : InDiscAlgebra H := by
    refine inDiscAlgebra_iff.2 ⟨?_, ?_⟩
    · exact (hG.differentiableOn.sub_const _).sub (by fun_prop)
    · exact (hG.continuousOn.sub continuousOn_const).sub (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hH.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hderiv : ∀ r : ℝ, 0 < r → r < 1 → deriv H r = deriv G r - a := by
    intro r h0 h1
    have hrb : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
    have hd := (hG.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hrb)).hasDerivAt
    have := (hd.sub_const (G 1)).sub (((hasDerivAt_id (r : ℂ)).sub_const 1).const_mul a)
    rw [mul_one] at this
    exact this.deriv
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδa⟩ := ha (ε / 16) (by positivity)
  set C : ℝ := 64 * M / δ ^ 4 with hC
  have hC0 : 0 ≤ C := by positivity
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, C * (1 - r ^ 2) < ε / 2 := by
    have : Tendsto (fun r : ℝ => C * (1 - r ^ 2)) (𝓝[<] 1) (𝓝 (C * (1 - 1 ^ 2))) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    refine this.eventually_lt_const ?_
    simp [hε]
  filter_upwards [hev, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr hr01
  obtain ⟨h0, h1⟩ := hr01
  rw [dist_eq_norm, ← hderiv r h0 h1, deriv_eq_circleAverage hH h0 h1]
  have h2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have hposz : ∀ z : ℂ, ‖z‖ = 1 → 0 < ‖z - r‖ := fun z hz => by
    have := norm_sub_norm_le z (r : ℂ)
    rw [hz, Complex.norm_real, Real.norm_of_nonneg h0.le] at this; linarith
  have hpt : ∀ z ∈ sphere (0 : ℂ) |1|, ‖derivKernel r z * H z‖ ≤
      ε / 2 * poissonKernel 0 r z + C * (1 - r ^ 2) := by
    intro z hz
    rw [abs_one, mem_sphere_zero_iff_norm] at hz
    have hp := hposz z hz
    have hP : poissonKernel 0 r z = (1 - r ^ 2) / ‖z - r‖ ^ 2 := by
      rw [poissonKernel_def, sub_zero, sub_zero, hz, Complex.norm_real, Real.norm_of_nonneg h0.le,
        one_pow]
    have hK := norm_derivKernel_le h0 h1 hz
    have hle := norm_sub_one_le h0 h1 hz
    have hP0 : 0 ≤ (1 - r ^ 2) / ‖z - r‖ ^ 2 := by positivity
    rw [norm_mul, hP]
    by_cases hzδ : ‖z - 1‖ < δ
    · have hHz := hδa z hz hzδ
      calc ‖derivKernel r z‖ * ‖H z‖
          ≤ (2 * (1 - r ^ 2) * ‖z - 1‖ / ‖z - r‖ ^ 4) * (ε / 16 * ‖z - 1‖) := by gcongr
        _ = ε / 8 * (1 - r ^ 2) / ‖z - r‖ ^ 4 * ‖z - 1‖ ^ 2 := by ring
        _ ≤ ε / 8 * (1 - r ^ 2) / ‖z - r‖ ^ 4 * (2 * ‖z - r‖) ^ 2 := by gcongr
        _ = ε / 2 * ((1 - r ^ 2) / ‖z - r‖ ^ 2) := by field_simp; ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · push Not at hzδ
      have hz2 : ‖z - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hz, norm_one]; norm_num)
      have hd : δ / 2 ≤ ‖z - r‖ := by linarith
      calc ‖derivKernel r z‖ * ‖H z‖
          ≤ (2 * (1 - r ^ 2) * 2 / (δ / 2) ^ 4) * M := by
            gcongr
            · refine hK.trans ?_
              gcongr
            · exact hM z (mem_closedBall_zero_iff.2 hz.le)
        _ = C * (1 - r ^ 2) := by rw [hC]; field_simp; ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hcP : ContinuousOn (poissonKernel 0 r) (sphere (0 : ℂ) 1) := by
    have : ContinuousOn (fun z : ℂ => (‖z - 0‖ ^ 2 - ‖(r : ℂ) - 0‖ ^ 2) /
        ‖(z - 0) - ((r : ℂ) - 0)‖ ^ 2) (sphere (0 : ℂ) 1) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
      have := hposz z (mem_sphere_zero_iff_norm.1 hz)
      rw [sub_zero, sub_zero]; positivity
    exact this
  have hcK : ContinuousOn (fun z => derivKernel r z * H z) (sphere (0 : ℂ) 1) := by
    refine ContinuousOn.mul (fun z hz => ?_) (hH.continuousOn.mono sphere_subset_closedBall)
    have hz := mem_sphere_zero_iff_norm.1 hz
    have h3 := pow_ne_zero 2 (norm_pos_iff.1 (hposz z hz))
    have h4 := pow_ne_zero 2 (norm_pos_iff.1 ((norm_one_sub_mul_eq (r := r) hz).symm ▸ hposz z hz))
    unfold derivKernel
    exact ContinuousWithinAt.sub (by fun_prop (disch := exact h3))
      (by fun_prop (disch := exact h4))
  have hIP : CircleIntegrable (poissonKernel 0 r) 0 1 := hcP.circleIntegrable zero_le_one
  have hP1 : circleAverage (poissonKernel 0 r) 0 1 = 1 := by
    have h := (diffContOnCl_const (c := (1 : ℂ)) (s := ball (0 : ℂ) 1) (𝕜 := ℂ)
      ).circleAverage_poissonKernel_smul hrb
    have h' := Complex.ofRealCLM.circleAverage_comp_comm hIP
    have e : (poissonKernel 0 r • fun _ : ℂ => (1 : ℂ)) = Complex.ofRealCLM ∘ poissonKernel 0 r := by
      funext z; simp
    rw [e, h'] at h
    exact Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  calc ‖circleAverage (fun z => derivKernel r z * H z) 0 1‖
      ≤ circleAverage (fun z => ‖derivKernel r z * H z‖) 0 1 := norm_circleAverage_le_circleAverage_norm
    _ ≤ circleAverage (fun z => ε / 2 * poissonKernel 0 r z + C * (1 - r ^ 2)) 0 1 :=
        circleAverage_mono (hcK.norm.circleIntegrable zero_le_one)
          (((hcP.const_mul _).add continuousOn_const).circleIntegrable zero_le_one) hpt
    _ = ε / 2 + C * (1 - r ^ 2) := by
        rw [circleAverage_fun_add ((hcP.const_mul _).circleIntegrable zero_le_one)
          (continuousOn_const.circleIntegrable zero_le_one), circleAverage_const]
        have : circleAverage (fun z => ε / 2 * poissonKernel 0 r z) 0 1 =
          ε / 2 * circleAverage (poissonKernel 0 r) 0 1 := circleAverage_fun_smul (a := ε / 2)
        rw [this, hP1, mul_one]
    _ < ε := by linarith

/-- **Fatou's theorem.** A bounded holomorphic function in the unit disc has a radial limit in
almost every direction. -/
theorem fatou {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ∀ᵐ t : ℝ, ∃ c, Tendsto (fun r : ℝ => f (r * Complex.exp (t * Complex.I))) (𝓝[<] 1) (𝓝 c) := by
  obtain ⟨G₀, hG₀⟩ := hf.isExactOn_ball
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hlip : LipschitzOnWith ⟨M, hM0⟩ G₀ (ball 0 1) :=
    (convex_ball (0 : ℂ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z hz => (hG₀ z hz).hasDerivWithinAt) fun z hz => hM z hz
  obtain ⟨G, hGl, hGe⟩ := hlip.extend_finite_dimension
  have hGd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G (f z) z := fun z hz =>
    (hG₀ z hz).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hGe hw).symm)
  have hGA : InDiscAlgebra G :=
    ⟨fun z hz => (hGd z hz).differentiableAt.differentiableWithinAt, hGl.continuous.continuousOn⟩
  have hexp : LipschitzWith 1 (fun t : ℝ => Complex.exp (t * Complex.I)) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have e : Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I) =
        Complex.exp (t * Complex.I) * (Complex.exp (Complex.I * (s - t : ℝ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)
  filter_upwards [(hGl.comp hexp).ae_differentiableAt_real] with t₀ ht₀
  set ζ := Complex.exp (t₀ * Complex.I) with hζ
  have hζ1 : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  set A := deriv (G ∘ fun t : ℝ => Complex.exp (t * Complex.I)) t₀ with hA
  have hder : HasDerivAt (G ∘ fun t : ℝ => Complex.exp (t * Complex.I)) A t₀ := ht₀.hasDerivAt
  -- rotate to the point `1`
  let G₁ : ℂ → ℂ := fun z => G (ζ * z)
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, ζ * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, hζ1, one_mul]; exact mem_ball_zero_iff.1 hz
  have hG₁d : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G₁ (f (ζ * z) * ζ) z := fun z hz => by
    have h1 : HasDerivAt (fun z => ζ * z) ζ z := by
      simpa using (hasDerivAt_id z).const_mul ζ
    exact (hGd _ (hmaps z hz)).comp z h1
  have hG₁ : InDiscAlgebra G₁ :=
    ⟨fun z hz => (hG₁d z hz).differentiableAt.differentiableWithinAt,
      (hGl.continuous.comp (continuous_const_mul ζ)).continuousOn⟩
  have hlim : Tendsto (fun r : ℝ => deriv G₁ r) (𝓝[<] 1) (𝓝 (A / Complex.I)) := by
    refine tendsto_deriv_radial hG₁ fun ε hε => ?_
    -- first order expansion in the angle
    let g : ℝ → ℂ := fun s => G₁ (Complex.exp (s * Complex.I)) - A / Complex.I * Complex.exp (s * Complex.I)
    have hg : HasDerivAt g 0 0 := by
      have h1 : HasDerivAt (fun s : ℝ => G₁ (Complex.exp (s * Complex.I))) A 0 := by
        have h2 : HasDerivAt (fun s : ℝ => t₀ + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add t₀
        have h3 : HasDerivAt (G ∘ fun t : ℝ => Complex.exp (t * Complex.I)) A (t₀ + 0) := by
          rwa [add_zero]
        have h4 := h3.scomp (0 : ℝ) h2
        rw [one_smul] at h4
        convert! h4 using 1
        funext s
        simp only [G₁, Function.comp, hζ]
        rw [← Complex.exp_add]; congr 2; push_cast; ring
      have h5 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I)) Complex.I 0 := by
        have h6 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
        simpa using h6.cexp
      have := h1.sub (h5.const_mul (A / Complex.I))
      rw [div_mul_cancel₀ _ Complex.I_ne_zero, sub_self] at this
      exact this
    have hlo := (hasDerivAt_iff_isLittleO.1 hg).def (c := 2 / π * ε) (by positivity)
    obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 hlo
    refine ⟨2 / π * δ, by positivity, fun z hz hzδ => ?_⟩
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    have hzarg : Complex.exp (z.arg * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at this
    have harg : 2 / π * |z.arg| ≤ ‖z - 1‖ := by
      have h1 : ‖z - 1‖ = 2 * |Real.sin (z.arg / 2)| := by
        conv_lhs => rw [← hzarg, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
        rw [Real.norm_eq_abs, abs_mul, abs_two]
      have h2 := Real.mul_abs_le_abs_sin (x := z.arg / 2) (by
        rw [abs_div, abs_two]; linarith [Complex.abs_arg_le_pi z])
      rw [abs_div, abs_two] at h2
      rw [h1]; linarith
    have hπ := Real.pi_pos
    have h1 : |z.arg| < δ := by
      have := harg.trans_lt hzδ
      exact lt_of_mul_lt_mul_left this (by positivity)
    have h2 := hδg (y := z.arg) (by rwa [dist_zero_right, Real.norm_eq_abs])
    simp only [g, hzarg, smul_zero, sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Real.norm_eq_abs] at h2
    have e : G₁ z - G₁ 1 - A / Complex.I * (z - 1) =
        G₁ z - A / Complex.I * z - (G₁ 1 - A / Complex.I * 1) := by ring
    rw [e]
    refine h2.trans ?_
    calc 2 / π * ε * |z.arg| = ε * (2 / π * |z.arg|) := by ring
      _ ≤ _ := by gcongr
  refine ⟨A / Complex.I / ζ, ?_⟩
  refine (hlim.div_const ζ).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
  rw [(hG₁d _ hrb).deriv, mul_div_cancel_right₀ _ hζ0, mul_comm]

end DiscAlgebraHomeomorphisms
