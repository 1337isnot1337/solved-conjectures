import Conjectures.RadialLimitsSmallCoefficients.Construction
import Conjectures.RadialLimitsSmallCoefficients.Hardy
import Conjectures.RadialLimitsSmallCoefficients.Oscillation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Radial limits of power series with small coefficients

This file states and proves the results of `results/radial-limits-small-coefficients/PROOF.md`,
which answer a question of Ortel and Schneider (1985), Problem 5.78 in Hayman and Lingham's
*Research Problems in Function Theory*.

* `theorem1`: Theorem 1.
* `corollary2_complex`, `corollary2_ereal`: Corollary 2, for complex and for extended real data.
* `corollary3`: Corollary 3, on lower and upper radial limits.
* `ortel_schneider`: the original question for extended real data, with coefficients in `ℓ^p` for
  all `p > 2`.
* `not_square_summable`: condition (A) cannot be replaced by square summability.
* `partial_sums_converge`, `coefficient_growth`: the positive part of Remark 2, and Remark 3.

The unit circle is `Circle`, with its Haar probability measure `mT`.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Real

namespace RadialLimitsSmallCoefficients

noncomputable section

/-- `f` is the sum in the open unit disc of the power series with coefficients `a`, and it satisfies
conditions (A) and (B).  Coefficients `a n = 0` contribute `0` to the sum in (A), whatever the value
of `ω` at `0` is. -/
structure Controlled (ω M : ℝ → ℝ) (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop where
  /-- `f z = ∑ a n z ^ n` for `|z| < 1`. -/
  series : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (f z)
  /-- Condition (A). -/
  gauge : Summable fun n => ‖a n‖ ^ 2 * ω ‖a n‖
  /-- Condition (B). -/
  major : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ M ‖z‖

/-- The function `f` is holomorphic in the unit disc. -/
theorem Controlled.differentiableOn {ω M : ℝ → ℝ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : Controlled ω M a f) : DifferentiableOn ℂ f (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  obtain ⟨ρ, h1, h2⟩ := exists_between hz
  have hρ : 0 ≤ ρ := (norm_nonneg z).trans h1.le
  have hd : DifferentiableOn ℂ (fun w => ∑' n, a n * w ^ n) (Metric.ball 0 ρ) :=
    Complex.differentiableOn_tsum_of_summable_norm (norm_summable h.series hρ h2)
      (fun n => by fun_prop) Metric.isOpen_ball fun n w hw => by
        rw [norm_mul, norm_pow]
        rw [mem_ball_zero_iff] at hw
        gcongr
  have hn : Metric.ball (0 : ℂ) ρ ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by simpa using h1)
  refine ((hd.differentiableAt hn).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hn] with w hw
  exact (h.series w ((mem_ball_zero_iff.1 hw).trans h2)).tsum_eq.symm

/-- **Theorem 1.**  The last clause adds that partial sums of the power series, along a fixed
sequence of lengths, have the prescribed behaviour on the circle itself.  The hypothesis `g 0 = 0` of
the written theorem is not needed. -/
theorem theorem1 {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : ℕ → Circle → ℂ}
    (hg : ∀ k, AEMeasurable (g k) mT)
    (hd : ∀ᵐ ζ ∂mT, Tendsto (fun k => g (k + 1) ζ - g k ζ) atTop (𝓝 0)) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ) (r : ℕ → ℝ) (N : ℕ → ℕ), Controlled ω M a f ∧
      0 < r 0 ∧ StrictMono r ∧ Tendsto r atTop (𝓝 1) ∧
      (∀ᵐ ζ : Circle ∂mT, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc (r k) (r (k + 1)),
        ‖f (t * (ζ : ℂ)) - g (k + 1) ζ‖ ≤ ε) ∧
      StrictMono N ∧ ∀ᵐ ζ : Circle ∂mT,
        Tendsto (fun k => ∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n - g k ζ) atTop (𝓝 0) := by
  obtain ⟨s, P, hF0, hV0, hr0, hs⟩ := exists_sequence hω hM hg
  have hC := cond_C hF0 hs hd
  refine ⟨coef P, fn P, rad s, fun k => (s k).D,
    ⟨fun z hz => fn_hasSum hs hz, cond_A hs hω, fun z hz => cond_B hM hV0 hr0 hs hz⟩,
    rad_pos hr0 hs 0, rad_mono hs, rad_tendsto hs, ?_, D_mono hs, ?_⟩
  · filter_upwards [hC] with ζ hζ ε hε
    obtain ⟨⟨b, hb, h⟩, -⟩ := hζ
    filter_upwards [h, hb.eventually_le_const hε] with k h1 h2 t ht
    exact (h1 t ht.1 ht.2).trans h2
  · filter_upwards [hC] with ζ hζ
    refine hζ.2.congr fun k => ?_
    rw [F_eval hF0 hs]

/-- Corollary 3 together with the corresponding statement for partial sums on the circle. -/
theorem prescribed_oscillation {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M)
    {u u' v v' : Circle → EReal} (hu : AEMeasurable u mT) (hu' : AEMeasurable u' mT)
    (hv : AEMeasurable v mT) (hv' : AEMeasurable v' mT)
    (huu : ∀ᵐ ζ ∂mT, u ζ ≤ u' ζ) (hvv : ∀ᵐ ζ ∂mT, v ζ ≤ v' ζ) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ) (N : ℕ → ℕ), Controlled ω M a f ∧ StrictMono N ∧
      (∀ᵐ ζ : Circle ∂mT,
        (liminf (fun t : ℝ => ((f (t * (ζ : ℂ))).re : EReal)) (𝓝[<] 1) = u ζ ∧
          limsup (fun t : ℝ => ((f (t * (ζ : ℂ))).re : EReal)) (𝓝[<] 1) = u' ζ) ∧
        (liminf (fun t : ℝ => ((f (t * (ζ : ℂ))).im : EReal)) (𝓝[<] 1) = v ζ ∧
          limsup (fun t : ℝ => ((f (t * (ζ : ℂ))).im : EReal)) (𝓝[<] 1) = v' ζ)) ∧
      ∀ᵐ ζ : Circle ∂mT,
        (liminf (fun k => ((∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n).re : EReal)) atTop = u ζ ∧
          limsup (fun k => ((∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n).re : EReal)) atTop
            = u' ζ) ∧
        (liminf (fun k => ((∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n).im : EReal)) atTop = v ζ ∧
          limsup (fun k => ((∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n).im : EReal)) atTop
            = v' ζ) := by
  set g : ℕ → Circle → ℂ := fun k ζ => ⟨osc k (u ζ) (u' ζ), osc k (v ζ) (v' ζ)⟩ with hg
  have hosc : ∀ (k : ℕ) {x y : Circle → EReal}, AEMeasurable x mT → AEMeasurable y mT →
      AEMeasurable (fun ζ => osc k (x ζ) (y ζ)) mT := fun k x y hx hy =>
    (((clip_measurable _).comp_aemeasurable hx).const_mul _).add
      (((clip_measurable _).comp_aemeasurable hy).const_mul _)
  have hgm : ∀ k, AEMeasurable (g k) mT := fun k =>
    Complex.measurableEquivRealProd.symm.measurable.comp_aemeasurable
      ((hosc k hu hu').prodMk (hosc k hv hv'))
  have hgd : ∀ ζ, Tendsto (fun k => g (k + 1) ζ - g k ζ) atTop (𝓝 0) := by
    intro ζ
    have h1 := (osc_diff (u ζ) (u' ζ)).prodMk_nhds (osc_diff (v ζ) (v' ζ))
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto (0, 0)).comp h1
  obtain ⟨a, f, r, N, hf, -, hr, hr1, hC, hN, hD⟩ :=
    theorem1 hω hM hgm (Eventually.of_forall hgd)
  have hrl : ∀ k, r k < 1 := fun k =>
    (hr (Nat.lt_succ_self k)).trans_le (hr.monotone.ge_of_tendsto hr1 _)
  refine ⟨a, f, N, hf, hN, ?_, ?_⟩
  · filter_upwards [hC, huu, hvv] with ζ h h1 h2
    have a1 := radial_transfer hr hrl hr1 (x := fun t => (f (t * (ζ : ℂ))).re)
      (y := fun k => osc k (u ζ) (u' ζ)) fun ε hε => (h ε hε).mono fun k hk t ht =>
        (Complex.abs_re_le_norm (f (t * (ζ : ℂ)) - g (k + 1) ζ)).trans (hk t ht)
    have a2 := radial_transfer hr hrl hr1 (x := fun t => (f (t * (ζ : ℂ))).im)
      (y := fun k => osc k (v ζ) (v' ζ)) fun ε hε => (h ε hε).mono fun k hk t ht =>
        (Complex.abs_im_le_norm (f (t * (ζ : ℂ)) - g (k + 1) ζ)).trans (hk t ht)
    rw [osc_liminf h1, osc_limsup h1] at a1
    rw [osc_liminf h2, osc_limsup h2] at a2
    exact ⟨a1, a2⟩
  · filter_upwards [hD, huu, hvv] with ζ h h1 h2
    have a1 := lims_congr (x := fun k => (∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n).re)
      (y := fun k => osc k (u ζ) (u' ζ)) ((Complex.continuous_re.tendsto 0).comp h)
    have a2 := lims_congr (x := fun k => (∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n).im)
      (y := fun k => osc k (v ζ) (v' ζ)) ((Complex.continuous_im.tendsto 0).comp h)
    rw [osc_liminf h1, osc_limsup h1] at a1
    rw [osc_liminf h2, osc_limsup h2] at a2
    exact ⟨a1, a2⟩

/-- **Corollary 3.**  The lower and upper radial limits of the real and imaginary parts can be
prescribed almost everywhere. -/
theorem corollary3 {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M)
    {u u' v v' : Circle → EReal} (hu : AEMeasurable u mT) (hu' : AEMeasurable u' mT)
    (hv : AEMeasurable v mT) (hv' : AEMeasurable v' mT)
    (huu : ∀ᵐ ζ ∂mT, u ζ ≤ u' ζ) (hvv : ∀ᵐ ζ ∂mT, v ζ ≤ v' ζ) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), Controlled ω M a f ∧ ∀ᵐ ζ : Circle ∂mT,
      (liminf (fun t : ℝ => ((f (t * (ζ : ℂ))).re : EReal)) (𝓝[<] 1) = u ζ ∧
        limsup (fun t : ℝ => ((f (t * (ζ : ℂ))).re : EReal)) (𝓝[<] 1) = u' ζ) ∧
      (liminf (fun t : ℝ => ((f (t * (ζ : ℂ))).im : EReal)) (𝓝[<] 1) = v ζ ∧
        limsup (fun t : ℝ => ((f (t * (ζ : ℂ))).im : EReal)) (𝓝[<] 1) = v' ζ) := by
  obtain ⟨a, f, -, h, -, h1, -⟩ := prescribed_oscillation hω hM hu hu' hv hv' huu hvv
  exact ⟨a, f, h, h1⟩

theorem tendsto_complex {ι : Type*} {l : Filter ι} {x : ι → ℂ} {c : ℂ}
    (h1 : Tendsto (fun i => ((x i).re : EReal)) l (𝓝 (c.re : EReal)))
    (h2 : Tendsto (fun i => ((x i).im : EReal)) l (𝓝 (c.im : EReal))) : Tendsto x l (𝓝 c) :=
  (Complex.equivRealProdCLM.symm.continuous.tendsto (c.re, c.im)).comp
    ((EReal.tendsto_coe.1 h1).prodMk_nhds (EReal.tendsto_coe.1 h2))

/-- Corollary 2 for complex data, together with the positive part of **Remark 2**: some sequence of
partial sums of the power series converges to `g` almost everywhere on the circle. -/
theorem partial_sums_converge {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : Circle → ℂ}
    (hg : AEMeasurable g mT) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ) (N : ℕ → ℕ), Controlled ω M a f ∧ StrictMono N ∧
      ∀ᵐ ζ : Circle ∂mT, Tendsto (fun t : ℝ => f (t * (ζ : ℂ))) (𝓝[<] 1) (𝓝 (g ζ)) ∧
        Tendsto (fun k => ∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n) atTop (𝓝 (g ζ)) := by
  have h1 : AEMeasurable (fun ζ => ((g ζ).re : EReal)) mT :=
    measurable_coe_real_ereal.comp_aemeasurable (Complex.measurable_re.comp_aemeasurable hg)
  have h2 : AEMeasurable (fun ζ => ((g ζ).im : EReal)) mT :=
    measurable_coe_real_ereal.comp_aemeasurable (Complex.measurable_im.comp_aemeasurable hg)
  obtain ⟨a, f, N, h, hN, h3, h4⟩ := prescribed_oscillation hω hM h1 h1 h2 h2
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨a, f, N, h, hN, ?_⟩
  filter_upwards [h3, h4] with ζ ⟨a1, a2⟩ ⟨b1, b2⟩
  exact ⟨tendsto_complex (tendsto_of_liminf_eq_limsup a1.1 a1.2)
    (tendsto_of_liminf_eq_limsup a2.1 a2.2), tendsto_complex
    (tendsto_of_liminf_eq_limsup b1.1 b1.2) (tendsto_of_liminf_eq_limsup b2.1 b2.2)⟩

/-- **Corollary 2**, complex data. -/
theorem corollary2_complex {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : Circle → ℂ}
    (hg : AEMeasurable g mT) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), Controlled ω M a f ∧
      ∀ᵐ ζ : Circle ∂mT, Tendsto (fun t : ℝ => f (t * (ζ : ℂ))) (𝓝[<] 1) (𝓝 (g ζ)) := by
  obtain ⟨a, f, _, h, -, h1⟩ := partial_sums_converge hω hM hg
  exact ⟨a, f, h, h1.mono fun _ hζ => hζ.1⟩

/-- **Corollary 2**, data in `[-∞, ∞]`.  The real part tends to `g ζ` in `[-∞, ∞]` and the imaginary
part tends to `0`.  Where `g ζ` is finite this says that `f (t ζ)` tends to `g ζ`. -/
theorem corollary2_ereal {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : Circle → EReal}
    (hg : AEMeasurable g mT) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), Controlled ω M a f ∧ ∀ᵐ ζ : Circle ∂mT,
      Tendsto (fun t : ℝ => ((f (t * (ζ : ℂ))).re : EReal)) (𝓝[<] 1) (𝓝 (g ζ)) ∧
        Tendsto (fun t : ℝ => (f (t * (ζ : ℂ))).im) (𝓝[<] 1) (𝓝 0) := by
  have h0 : AEMeasurable (fun _ : Circle => ((0 : ℝ) : EReal)) mT := aemeasurable_const
  obtain ⟨a, f, h, h1⟩ := corollary3 hω hM hg hg h0 h0
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  refine ⟨a, f, h, h1.mono fun ζ hζ => ⟨tendsto_of_liminf_eq_limsup hζ.1.1 hζ.1.2, ?_⟩⟩
  exact EReal.tendsto_coe.1 (tendsto_of_liminf_eq_limsup hζ.2.1 hζ.2.2)

/-! ### Consequences of condition (A) -/

/-- Condition (A) implies that the coefficients tend to zero. -/
theorem coefficients_tendsto_zero {ω : ℝ → ℝ} (hω : IsGauge ω) {a : ℕ → ℂ}
    (h : Summable fun n => ‖a n‖ ^ 2 * ω ‖a n‖) : Tendsto a atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε ^ 2 * ω ε := mul_pos (by positivity) (hω.pos ε hε)
  filter_upwards [h.tendsto_atTop_zero.eventually_lt_const hp] with n hn
  rw [dist_zero_right, norm_norm]
  by_contra hc
  have hc' := not_lt.1 hc
  have h1 := hω.mono hε (hε.trans_le hc') hc'
  have := hω.pos ε hε
  exact absurd hn (not_lt.2 (by gcongr))

/-- The gauge `1 / log (e + 1 / t)`. -/
def logGauge (t : ℝ) : ℝ := 1 / Real.log (Real.exp 1 + 1 / t)

theorem logGauge_isGauge : IsGauge logGauge := by
  have h1 : ∀ t : ℝ, 0 < t → 1 < Real.log (Real.exp 1 + 1 / t) := fun t ht => by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : 0 < 1 / t := by positivity
    linarith
  refine ⟨fun t ht => one_div_pos.2 (zero_lt_one.trans (h1 t ht)), fun s hs t ht hst => ?_, ?_⟩
  · have hs' : 0 < s := hs
    refine one_div_le_one_div_of_le (zero_lt_one.trans (h1 t ht)) ?_
    have : 0 < t := ht
    gcongr
  · have : Tendsto (fun t : ℝ => Real.log (Real.exp 1 + 1 / t)) (𝓝[>] 0) atTop := by
      refine Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ ?_)
      exact (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun t => (one_div t).symm
    exact this.inv_tendsto_atTop.congr fun t => (one_div _).symm

/-- For the gauge `1 / log (e + 1 / t)`, condition (A) puts the coefficients in `ℓ^p` for every
`p > 2`. -/
theorem summable_rpow_of_logGauge {a : ℕ → ℂ}
    (h : Summable fun n => ‖a n‖ ^ 2 * logGauge ‖a n‖) {p : ℝ} (hp : 2 < p) :
    Summable fun n => ‖a n‖ ^ p := by
  have hω := logGauge_isGauge
  have ha := (tendsto_zero_iff_norm_tendsto_zero.1 (coefficients_tendsto_zero hω h))
  have hq : 0 < p - 2 := by linarith
  refine Summable.of_norm_bounded_eventually_nat (h.mul_left (4 ^ (p - 2) / (p - 2))) ?_
  filter_upwards [ha.eventually_le_const zero_lt_one] with n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases (norm_nonneg (a n)).eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by linarith)]; simp
  set t := ‖a n‖
  have hL : 0 < Real.log (Real.exp 1 + 1 / t) := one_div_pos.1 (hω.pos t h0)
  have h1 : Real.log (Real.exp 1 + 1 / t) ≤ (4 / t) ^ (p - 2) / (p - 2) := by
    refine (Real.log_le_rpow_div (by positivity) hq).trans ?_
    gcongr
    have : 1 ≤ 1 / t := by rw [le_div_iff₀ h0]; linarith
    have := Real.exp_one_lt_three
    rw [show 4 / t = 3 * (1 / t) + 1 / t by ring]
    linarith
  have h2 : t ^ (p - 2) * Real.log (Real.exp 1 + 1 / t) ≤ 4 ^ (p - 2) / (p - 2) := by
    calc _ ≤ t ^ (p - 2) * ((4 / t) ^ (p - 2) / (p - 2)) := by gcongr
      _ = _ := by
        rw [Real.div_rpow (by norm_num) h0.le]
        have := (Real.rpow_pos_of_pos h0 (p - 2)).ne'
        field_simp
  have h3 : t ^ p = t ^ 2 * t ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h0]; congr 1; push_cast; ring
  rw [h3, logGauge, ← mul_assoc, mul_one_div, le_div_iff₀ hL]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

/-- **The question of Ortel and Schneider** (Problem 5.78 of Hayman and Lingham), in the strong form
of the results page: the coefficients tend to zero and lie in `ℓ^p` for every `p > 2`. -/
theorem ortel_schneider {g : Circle → EReal} (hg : AEMeasurable g mT) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (f z)) ∧
      Tendsto a atTop (𝓝 0) ∧ (∀ p : ℝ, 2 < p → Summable fun n => ‖a n‖ ^ p) ∧
      ∀ᵐ ζ : Circle ∂mT,
        Tendsto (fun t : ℝ => ((f (t * (ζ : ℂ))).re : EReal)) (𝓝[<] 1) (𝓝 (g ζ)) ∧
          Tendsto (fun t : ℝ => (f (t * (ζ : ℂ))).im) (𝓝[<] 1) (𝓝 0) := by
  have hM : IsMajorant fun t => 1 / (1 - t) := by
    refine ⟨fun t ht => one_div_pos.2 (by linarith [ht.2]), fun s hs t ht hst =>
      one_div_le_one_div_of_le (by linarith [ht.2]) (by linarith), fun A => ?_⟩
    have hA : 0 < |A| + 2 := by positivity
    have h1 : 1 / (|A| + 2) ≤ 1 := by
      rw [div_le_one hA]; linarith [abs_nonneg A]
    have h2 : 0 < 1 / (|A| + 2) := by positivity
    refine ⟨1 - 1 / (|A| + 2), ⟨by linarith, by linarith⟩, ?_⟩
    rw [sub_sub_cancel, one_div_one_div]
    linarith [le_abs_self A]
  obtain ⟨a, f, h, h1⟩ := corollary2_ereal logGauge_isGauge hM hg
  exact ⟨a, f, h.differentiableOn, h.series, coefficients_tendsto_zero logGauge_isGauge h.gauge,
    fun p hp => summable_rpow_of_logGauge h.gauge hp, h1⟩

/-- Condition (A) cannot be replaced by square summability: a power series with square summable
coefficients whose radial limit is zero on a set of positive (outer) measure is zero. -/
theorem not_square_summable {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (f z))
    (ha : Summable fun n => ‖a n‖ ^ 2) {E : Set Circle} (hE : mT E ≠ 0)
    (h0 : ∀ ζ ∈ E, Tendsto (fun t : ℝ => f (t * (ζ : ℂ))) (𝓝[<] 1) (𝓝 0)) :
    (∀ n, a n = 0) ∧ ∀ z : ℂ, ‖z‖ < 1 → f z = 0 := by
  have h := hardy_unique hf ha fun h => hE (measure_mono_null (fun ζ hζ => h0 ζ hζ) h)
  refine ⟨h, fun z hz => (hf z hz).unique ?_⟩
  simp [h, hasSum_zero]

/-- **Remark 3**: condition (B) controls the coefficients by their index. -/
theorem coefficient_growth {M : ℝ → ℝ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (f z))
    (hB : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ M ‖z‖) {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 ≤ 16 * M (1 - 1 / N) ^ 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN'
  have hN0 : 0 < 1 / (N : ℝ) := by positivity
  set r : ℝ := 1 - 1 / N with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hq : 1 / 4 ≤ r ^ N := by
    have h1 := one_add_mul_self_le_rpow_one_add (s := -(1 / (N : ℝ))) (by linarith)
      (p := N / 2) (by linarith)
    have h2 : 1 + (N : ℝ) / 2 * -(1 / N) = 1 / 2 := by field_simp; norm_num
    rw [h2, ← sub_eq_add_neg] at h1
    have h3 : (r ^ ((N : ℝ) / 2)) ^ 2 = r ^ N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rw [← h3]
    nlinarith
  have hq2 : 1 ≤ 16 * r ^ (2 * N) := by
    rw [mul_comm 2 N, pow_mul]; nlinarith
  have hP := parseval_le hf hr0 hr1 (A := M r) (fun ζ => by
    have hn : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
    have := hB (r * (ζ : ℂ)) (by rwa [hn])
    rwa [hn] at this) (N + 1)
  calc _ ≤ ∑ n ∈ Finset.range (N + 1), 16 * (‖a n‖ ^ 2 * r ^ (2 * n)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 : r ^ (2 * N) ≤ r ^ (2 * n) :=
          pow_le_pow_of_le_one hr0 hr1.le (by rw [Finset.mem_range] at hn; omega)
        nlinarith [sq_nonneg ‖a n‖]
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr

/-! ### Data given as functions of the angle -/

/-- The angle in `[0, 2π)` of a point of the circle. -/
def ang (ζ : Circle) : ℝ := if Complex.arg ζ < 0 then Complex.arg ζ + 2 * π else Complex.arg ζ

theorem ang_measurable : Measurable ang := by
  have h : Measurable fun ζ : Circle => Complex.arg ζ :=
    Complex.measurable_arg.comp circle_coe_cont.measurable
  exact Measurable.ite (measurableSet_lt h measurable_const) (h.add_const _) h

theorem ang_exp {t : ℝ} (ht : t ∈ Ico 0 (2 * π)) : ang (Circle.exp t) = t := by
  rcases le_or_gt t π with h | h
  · have : Complex.arg (Circle.exp t) = t := Circle.arg_exp (by linarith [ht.1, Real.pi_pos]) h
    rw [ang, this, ite_eq_right (not_lt.2 ht.1)]
  · have h1 : Circle.exp t = Circle.exp (t - 2 * π) := (Circle.exp_sub_two_pi t).symm
    have : Complex.arg (Circle.exp t) = t - 2 * π := by
      rw [h1]; exact Circle.arg_exp (by linarith) (by linarith [ht.2, Real.pi_pos])
    rw [ang, this, ite_eq_left (by linarith [ht.2])]; ring

/-- Corollary 2 for extended real data, with angles in `[0, 2π)` and Lebesgue measure. -/
theorem corollary2_ereal_angle {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : ℝ → EReal}
    (hg : Measurable g) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), Controlled ω M a f ∧
      ∀ᵐ t : ℝ ∂volume.restrict (Ico 0 (2 * π)),
        Tendsto (fun r : ℝ => ((f (r * Complex.exp (t * Complex.I))).re : EReal)) (𝓝[<] 1)
          (𝓝 (g t)) ∧
        Tendsto (fun r : ℝ => (f (r * Complex.exp (t * Complex.I))).im) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨a, f, h, h1⟩ := corollary2_ereal hω hM (hg.comp ang_measurable).aemeasurable
  refine ⟨a, f, h, ?_⟩
  filter_upwards [ae_mT_iff.1 h1, ae_restrict_mem measurableSet_Ico] with t h2 ht
  rwa [Function.comp_apply, ang_exp ht] at h2

/-- Corollary 2 for complex data, with angles in `[0, 2π)` and Lebesgue measure. -/
theorem corollary2_complex_angle {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : ℝ → ℂ}
    (hg : Measurable g) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), Controlled ω M a f ∧
      ∀ᵐ t : ℝ ∂volume.restrict (Ico 0 (2 * π)),
        Tendsto (fun r : ℝ => f (r * Complex.exp (t * Complex.I))) (𝓝[<] 1) (𝓝 (g t)) := by
  obtain ⟨a, f, h, h1⟩ := corollary2_complex hω hM (hg.comp ang_measurable).aemeasurable
  refine ⟨a, f, h, ?_⟩
  filter_upwards [ae_mT_iff.1 h1, ae_restrict_mem measurableSet_Ico] with t h2 ht
  rwa [Function.comp_apply, ang_exp ht] at h2

end

noncomputable section LogFormula

/-- The closed logarithmic formula for `G` in Section 1 of the written proof, with the principal
logarithm. -/
theorem G_eq_log {ξ : ℂ} (h : OffSeg ξ) :
    G ξ = 6 * (ξ * (1 - ξ) * Complex.log (ξ / (ξ - 1)) + ξ - 1 / 2) := by
  have h1 : ξ - 1 ≠ 0 := by simpa using h 1 ⟨zero_le_one, le_rfl⟩
  have hs : ∀ σ ∈ Icc (0 : ℝ) 1, (ξ - σ) / (ξ - 1) ∈ Complex.slitPlane := by
    intro σ hσ
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hc
    obtain ⟨hre, him⟩ := Complex.le_def.1 hc
    set w := (ξ - σ) / (ξ - 1) with hw
    have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
    have hw0 : w.re ≤ 0 := by simpa using hre
    have hpos : 0 < 1 - w.re := by linarith
    have e : ξ - σ = w.re * (ξ - 1) := by
      rw [← hwr, hw, div_mul_cancel₀ _ h1]
    -- then `ξ = (σ - w) / (1 - w)` lies in the segment
    refine h ((σ - w.re) / (1 - w.re))
      ⟨div_nonneg (by linarith [hσ.1]) hpos.le, (div_le_one hpos).2 (by linarith [hσ.2])⟩ ?_
    have hne : (1 : ℂ) - w.re ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    rw [sub_eq_zero, eq_div_iff hne]
    linear_combination e
  have hd : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => 6 * ((t : ℂ) ^ 2 / 2 + (ξ - 1) * t -
        ξ * (1 - ξ) * Complex.log ((ξ - t) / (ξ - 1))))
      ((wt σ : ℂ) * (ξ - σ)⁻¹) σ := by
    intro σ hσ
    rw [uIcc_of_le zero_le_one] at hσ
    have a1 := h σ hσ
    have b0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 σ := Complex.ofRealCLM.hasDerivAt
    have b1 := ((b0.const_sub ξ).div_const (ξ - 1)).clog_real (hs σ hσ)
    convert (((b0.pow 2).div_const 2).add (b0.const_mul (ξ - 1))).sub
      (b1.const_mul (ξ * (1 - ξ))) |>.const_mul 6 using 1
    simp only [wt]
    push_cast
    field_simp
    ring
  rw [G, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intble_kernel h wt_cont (by simp) (by simp))]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, div_self h1, Complex.log_one]
  ring

end LogFormula

end RadialLimitsSmallCoefficients
