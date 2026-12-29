import Conjectures.ErdosContinuumLemniscateArea.Potential
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integration by parts with a logarithmic end

The divergence theorem for fields on the plane whose size at infinity is known, and its
consequences for two functions that behave like `log |z| + c` at infinity.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-! ### Cutoffs at infinity -/

/-- The cutoff that is `1` for `|z| ≤ ρ` and `0` for `|z|² ≥ 2 ρ²`. -/
def far (ρ : ℝ) (z : ℂ) : ℝ := 1 - step (‖z‖ ^ 2 / ρ ^ 2 - 1)

def dfar (ρ : ℝ) (z : ℂ) : ℂ := ((-(deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) / ρ ^ 2) : ℝ) : ℂ) * conj z

lemma hasWirt_far (ρ : ℝ) (z : ℂ) : ∃ b, HasWirt (fun w => (far ρ w : ℂ)) (dfar ρ z) b z := by
  have h := (hasWirt_const 1 z).sub ((hasWirt_sq_norm z).real_comp (φ := fun t =>
    step (t / ρ ^ 2 - 1)) ((hasDerivAt_step (‖z‖ ^ 2 / ρ ^ 2 - 1)).comp (‖z‖ ^ 2)
      (((hasDerivAt_id (‖z‖ ^ 2)).div_const (ρ ^ 2)).sub_const 1)))
  refine ⟨_, (h.congr (Eventually.of_forall fun w => ?_)).congr_vals ?_ rfl⟩
  · simp [far]
  · simp only [dfar]; push_cast; ring

lemma contDiff_far (ρ : ℝ) : ContDiff ℝ 1 (fun w => (far ρ w : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp (g := Complex.ofRealCLM) (f := far ρ) ?_
  exact contDiff_const.sub ((contDiff_step.of_le (by norm_num)).comp
    (((contDiff_norm_sq ℝ).div_const _).sub contDiff_const))

lemma far_nonneg (ρ : ℝ) (z : ℂ) : 0 ≤ far ρ z := sub_nonneg.2 (step_le_one _)

lemma far_one {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ) : far ρ z = 1 := by
  rw [far, step_zero, sub_zero]
  rw [sub_nonpos, div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg z) hz 2

lemma far_zero {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 2 * ρ ≤ ‖z‖) : far ρ z = 0 := by
  rw [far, step_one, sub_self]
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith

lemma dfar_ne {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (h : dfar ρ z ≠ 0) : ρ < ‖z‖ ∧ ‖z‖ < 2 * ρ := by
  constructor
  · by_contra hz
    push Not at hz
    refine h ?_
    rw [dfar, deriv_step_eq_zero (Or.inl ?_)]
    · simp
    rw [sub_nonpos, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  · by_contra hz
    push Not at hz
    refine h ?_
    rw [dfar, deriv_step_eq_zero (Or.inr ?_)]
    · simp
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith

/-- The flux constant. Its exact value is not needed. -/
def flux : ℝ := ∫ z : ℂ, deriv step (‖z‖ ^ 2 - 1)

lemma continuous_dstep_sq : Continuous fun z : ℂ => deriv step (‖z‖ ^ 2 - 1) :=
  continuous_deriv_step.comp (by fun_prop)

lemma hasCompactSupport_dstep_sq : HasCompactSupport fun z : ℂ => deriv step (‖z‖ ^ 2 - 1) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => ?_
  have : 2 < ‖z‖ := by simpa using hz
  exact deriv_step_eq_zero (Or.inr (by nlinarith))

lemma flux_pos : 0 < flux := by
  obtain ⟨t, ht, hd⟩ := exists_deriv_eq_slope step (show (0 : ℝ) < 1 by norm_num)
    contDiff_step.continuous.continuousOn (contDiff_step.differentiable (by norm_num)).differentiableOn
  rw [step_zero le_rfl, step_one le_rfl] at hd
  refine continuous_dstep_sq.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_dstep_sq (fun z => deriv_step_nonneg _) (x := ((√(t + 1) : ℝ) : ℂ)) ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith [ht.1]), add_sub_cancel_right, hd]
  norm_num

lemma integral_dstep_scaled {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z : ℂ, deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) / ρ ^ 2 = flux := by
  have h := Measure.integral_comp_inv_smul (volume : Measure ℂ)
    (fun z : ℂ => deriv step (‖z‖ ^ 2 - 1)) ρ
  have e : ∀ z : ℂ, deriv step (‖ρ⁻¹ • z‖ ^ 2 - 1) = deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, mul_pow, inv_pow, inv_mul_eq_div]
  simp only [e, Complex.finrank_real_complex, abs_of_pos (pow_pos hρ 2), smul_eq_mul] at h
  rw [integral_div, h, flux]
  field_simp

/-! ### The divergence theorem with an end -/

/-- The field `X` is `k / (2 conj z)` at infinity, up to a smaller error. -/
def FieldEnd (X : ℂ → ℂ) (k : ℝ) : Prop :=
  ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 1 ≤ ρ₀ ∧ ∀ z : ℂ, ρ₀ ≤ ‖z‖ →
    ‖X z - k / (2 * conj z)‖ ≤ C * √‖z‖ / ‖z‖ ^ 2

theorem tendsto_boundary {X : ℂ → ℂ} (hX : Continuous X) {k : ℝ} (hk : FieldEnd X k) :
    Tendsto (fun n : ℕ => ∫ z, (dfar (n + 1) z * X z).re) atTop (𝓝 (-(k * flux / 2))) := by
  obtain ⟨C, ρ₀, hC, hρ₀, hb⟩ := hk
  obtain ⟨K, hK, hKb⟩ := exists_step_bound
  have hcont : ∀ ρ : ℝ, Continuous (dfar ρ) := fun ρ => by
    unfold dfar
    exact (Complex.continuous_ofReal.comp ((continuous_deriv_step.comp
      (by fun_prop)).div_const _).neg).mul Complex.continuous_conj
  have key : ∀ᶠ n : ℕ in atTop, ‖(∫ z, (dfar (n + 1) z * X z).re) - (-(k * flux / 2))‖ ≤
      (16 * Real.pi * K * C) / √((n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop ⌈ρ₀⌉₊] with n hn
    set ρ : ℝ := n + 1 with hρd
    have hρ1 : ρ₀ ≤ ρ := (Nat.le_ceil _).trans (by
      have : (⌈ρ₀⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have hρ : 0 < ρ := by linarith
    have hcs : HasCompactSupport fun z => (dfar ρ z * X z).re :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * ρ)) fun z hz => by
        have hz' : 2 * ρ < ‖z‖ := by simpa using hz
        have : dfar ρ z = 0 := by
          by_contra h; exact absurd (dfar_ne hρ h).2 (not_lt.2 hz'.le)
        rw [this]; simp
    have hi1 : Integrable fun z => (dfar ρ z * X z).re :=
      (Complex.continuous_re.comp ((hcont ρ).mul hX)).integrable_of_hasCompactSupport hcs
    have hi2 : Integrable fun z : ℂ => -(k / 2 * (deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) / ρ ^ 2)) := by
      refine Continuous.integrable_of_hasCompactSupport (continuous_const.mul
        ((continuous_deriv_step.comp (by fun_prop)).div_const _)).neg
        (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * ρ)) fun z hz => ?_)
      have hz' : 2 * ρ < ‖z‖ := by simpa using hz
      rw [deriv_step_eq_zero (Or.inr ?_)]
      · simp
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith
    have e1 : -(k * flux / 2) =
        ∫ z : ℂ, -(k / 2 * (deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) / ρ ^ 2)) := by
      rw [integral_neg, integral_const_mul, integral_dstep_scaled hρ]; ring
    rw [e1, ← integral_sub hi1 hi2]
    have hpt : ∀ z : ℂ, ‖(dfar ρ z * X z).re -
        -(k / 2 * (deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) / ρ ^ 2))‖ ≤
        (closedBall (0 : ℂ) (2 * ρ)).indicator (fun _ => 4 * K * C / (ρ ^ 2 * √ρ)) z := by
      intro z
      by_cases hd : dfar ρ z = 0
      · have h0 : deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) = 0 := by
          by_cases hz : z = 0
          · exact deriv_step_eq_zero (Or.inl (by simp [hz]))
          · rw [dfar, mul_eq_zero] at hd
            rcases hd with hd | hd
            · have : -(deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) / ρ ^ 2) = 0 := by exact_mod_cast hd
              rw [neg_eq_zero, div_eq_zero_iff] at this
              exact this.resolve_right (by positivity)
            · exact absurd (by simpa using hd) hz
        rw [hd, h0]
        simp only [zero_mul, Complex.zero_re, zero_div, mul_zero, neg_zero, sub_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · obtain ⟨h1, h2⟩ := dfar_ne hρ hd
        have hz0 : 0 < ‖z‖ := hρ.trans h1
        have hzc : conj z ≠ 0 := by simpa using norm_pos_iff.1 hz0
        rw [indicator_of_mem (by simpa using h2.le)]
        have e2 : (dfar ρ z * X z).re - -(k / 2 * (deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) / ρ ^ 2)) =
            (dfar ρ z * (X z - k / (2 * conj z))).re := by
          have : dfar ρ z * (X z - k / (2 * conj z)) = dfar ρ z * X z -
              ((-(k / 2 * (deriv step (‖z‖ ^ 2 / ρ ^ 2 - 1) / ρ ^ 2)) : ℝ) : ℂ) := by
            rw [mul_sub]; congr 1
            simp only [dfar]; push_cast; field_simp
          rw [this, Complex.sub_re, Complex.ofReal_re]
        rw [e2]
        have hdn : ‖dfar ρ z‖ ≤ K / ρ ^ 2 * (2 * ρ) := by
          rw [dfar, norm_mul, Complex.norm_conj, Complex.norm_real, norm_neg, norm_div,
            Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ ρ ^ 2 by positivity)]
          gcongr
          exact hKb _
        have hsq : 0 < √ρ := Real.sqrt_pos.2 hρ
        have hXn : ‖X z - k / (2 * conj z)‖ ≤ 2 * C / (ρ * √ρ) := by
          refine (hb z (hρ1.trans h1.le)).trans ?_
          have hs1 : √‖z‖ ≤ 2 * √ρ := by
            rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hρ.le]; linarith
          calc C * √‖z‖ / ‖z‖ ^ 2 ≤ C * (2 * √ρ) / ρ ^ 2 := by gcongr
            _ = 2 * C / (ρ * √ρ) := by
              rw [div_eq_div_iff (by positivity) (by positivity)]
              have := Real.mul_self_sqrt hρ.le
              linear_combination (2 * C * ρ) * this
        calc ‖(dfar ρ z * (X z - k / (2 * conj z))).re‖ ≤ ‖dfar ρ z‖ * ‖X z - k / (2 * conj z)‖ := by
              rw [Real.norm_eq_abs, ← norm_mul]; exact Complex.abs_re_le_norm _
          _ ≤ K / ρ ^ 2 * (2 * ρ) * (2 * C / (ρ * √ρ)) := by gcongr
          _ = _ := by field_simp; ring
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne))
      (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, measureReal_def,
      Complex.volume_closedBall]
    have hsq : 0 < √ρ := Real.sqrt_pos.2 hρ
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (show 0 ≤ 2 * ρ by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
    field_simp
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) key ?_
  refine tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ?_)
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- **The divergence theorem for a field with a known end.** -/
theorem tendsto_div {X A B : ℂ → ℂ} (hX : ContDiff ℝ 1 X) (h : ∀ z, HasWirt X (A z) (B z) z)
    (hA : Continuous fun z => (A z).re) {k : ℝ} (hk : FieldEnd X k) :
    Tendsto (fun n : ℕ => ∫ z, far (n + 1) z * (A z).re) atTop (𝓝 (k * flux / 2)) := by
  have h1 := (tendsto_boundary hX.continuous hk).neg
  rw [neg_neg] at h1
  refine h1.congr fun n => ?_
  have hρ : (0 : ℝ) < n + 1 := by positivity
  have hvan : ∀ z : ℂ, z ∉ closedBall (0 : ℂ) (2 * (n + 1)) → far (n + 1) z = 0 := fun z hz =>
    far_zero hρ (by have : 2 * ((n : ℝ) + 1) < ‖z‖ := by simpa using hz
                    exact this.le)
  have hvan' : ∀ z : ℂ, z ∉ closedBall (0 : ℂ) (2 * (n + 1)) → dfar (n + 1) z = 0 := fun z hz => by
    have hz' : 2 * ((n : ℝ) + 1) < ‖z‖ := by simpa using hz
    by_contra h; exact absurd (dfar_ne hρ h).2 (not_lt.2 hz'.le)
  choose b hb using hasWirt_far (n + 1 : ℝ)
  have h2 := integral_div_eq_zero ((contDiff_far (n + 1 : ℝ)).mul hX)
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * (n + 1))) fun z hz => by
      rw [hvan z hz]; simp) fun z => (hb z).mul (h z)
  have hdc : Continuous (dfar (n + 1 : ℝ)) := by
    unfold dfar
    exact (Complex.continuous_ofReal.comp ((continuous_deriv_step.comp
      (by fun_prop)).div_const _).neg).mul Complex.continuous_conj
  have hi1 : Integrable fun z => (dfar (n + 1) z * X z).re :=
    (Complex.continuous_re.comp (hdc.mul hX.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * (n + 1))) fun z hz => by
        simp only [Function.comp_apply, Pi.mul_apply]; rw [hvan' z hz]; simp)
  have hfc : Continuous (far (n + 1 : ℝ)) :=
    continuous_const.sub (contDiff_step.continuous.comp (by fun_prop))
  have hi2 : Integrable fun z => far (n + 1) z * (A z).re :=
    (hfc.mul hA).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * (n + 1))) fun z hz => by
        simp only [Pi.mul_apply]; rw [hvan z hz]; simp)
  have e : ∀ z, 2 * (dfar (n + 1) z * X z + far (n + 1) z * A z).re =
      2 * ((dfar (n + 1) z * X z).re + far (n + 1) z * (A z).re) := fun z => by
    rw [Complex.add_re, Complex.re_ofReal_mul]
  simp only [e] at h2
  rw [integral_const_mul, integral_add hi1 hi2] at h2
  linarith

/-- The same statement for a field whose divergence has compact support. -/
theorem integral_div_end {X A B : ℂ → ℂ} (hX : ContDiff ℝ 1 X) (h : ∀ z, HasWirt X (A z) (B z) z)
    (hA : Continuous fun z => (A z).re) (hc : HasCompactSupport fun z => (A z).re) {k : ℝ}
    (hk : FieldEnd X k) : ∫ z, (A z).re = k * flux / 2 := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (tendsto_div hX h hA hk)
  obtain ⟨M, hM⟩ := hc.isCompact.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop ⌈M⌉₊] with n hn
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  by_cases hz : (A z).re = 0
  · rw [hz, mul_zero]
  · rw [far_one (by positivity), one_mul]
    have h1 := hM z (subset_closure hz)
    have h2 : (⌈M⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil M]

end

end ErdosContinuumLemniscateArea
