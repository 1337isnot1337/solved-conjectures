import Conjectures.FinelyOpenFinitePaths.Transport
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Energy bounds

For a function `U ≥ 0` with `ΔU = σ - κ`, `σ, κ ≥ 0` and `∫ κ ≤ 1`, the integral of `‖∇U‖²` over
`{U < t}` is at most `e t`.  With the Sobolev inequality this bounds the integral of `‖∇U‖` over
`{U ≥ t}`, uniformly in `U`.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian Gradient

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- The functions to which the bounds apply. -/
structure IsAdm (c : Eu n) (R : ℝ) (U κ : Eu n → ℝ) : Prop where
  smooth : ContDiff ℝ 2 U
  nonneg : ∀ z, 0 ≤ U z
  support : ∀ z ∉ closedBall c R, U z = 0
  cont : Continuous κ
  integrable : Integrable κ
  kappa_nonneg : ∀ z, 0 ≤ κ z
  sigma_nonneg : ∀ z, 0 ≤ Δ U z + κ z
  mass : ∫ z, κ z ≤ 1

variable {c : Eu n} {R : ℝ} {U κ : Eu n → ℝ}

lemma IsAdm.compact (h : IsAdm c R U κ) : HasCompactSupport U :=
  HasCompactSupport.intro (isCompact_closedBall c R) h.support

lemma norm_fderiv_sq (f : Eu n → ℝ) (y : Eu n) :
    ‖fderiv ℝ f y‖ ^ 2 = ∑ i, (fderiv ℝ f y (ev i)) ^ 2 := by
  rw [← norm_gradient, EuclideanSpace.real_norm_sq_eq]
  simp_rw [gradient_apply]

/-- The truncation `t (1 - exp (-U / t))`. -/
noncomputable def trunc (t : ℝ) (U : Eu n → ℝ) (y : Eu n) : ℝ := t * (1 - Real.exp (-(U y / t)))

lemma contDiff_trunc (t : ℝ) (hU : ContDiff ℝ 2 U) : ContDiff ℝ 2 (trunc t U) :=
  contDiff_const.mul (contDiff_const.sub (hU.div_const t).neg.exp)

lemma fderiv_trunc {t : ℝ} (ht : 0 < t) (hU : ContDiff ℝ 2 U) (y : Eu n) :
    fderiv ℝ (trunc t U) y = Real.exp (-(U y / t)) • fderiv ℝ U y := by
  have h1 := ((hU.differentiable two_ne_zero) y).hasFDerivAt
  have h2 := (((h1.mul_const t⁻¹).neg.exp.const_sub 1).const_mul t)
  have h3 : HasFDerivAt (trunc t U) (Real.exp (-(U y / t)) • fderiv ℝ U y) y := by
    have h4 : t • -(Real.exp ((-fun y => U y * t⁻¹) y) • -(t⁻¹ • fderiv ℝ U y)) =
        Real.exp (-(U y / t)) • fderiv ℝ U y := by
      rw [smul_neg, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul, Pi.neg_apply, div_eq_mul_inv]
      congr 1; field_simp
    rw [h4] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun v => by
      rw [trunc, div_eq_mul_inv]; rfl)
  exact h3.fderiv

lemma IsAdm.energy (h : IsAdm c R U κ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => Real.exp (-(U y / t)) * ‖fderiv ℝ U y‖ ^ 2) ∧
      ∫ y, Real.exp (-(U y / t)) * ‖fderiv ℝ U y‖ ^ 2 ≤ t := by
  have hc := h.compact
  have hcd : Continuous (fderiv ℝ U) := h.smooth.continuous_fderiv two_ne_zero
  have hce : Continuous fun y => Real.exp (-(U y / t)) :=
    Real.continuous_exp.comp (h.smooth.continuous.div_const t).neg
  have hci : ∀ i, Continuous fun y => fderiv ℝ U y (ev i) := fun i => hcd.clm_apply continuous_const
  have hI : ∀ i, Integrable fun y => fderiv ℝ (trunc t U) y (ev i) * fderiv ℝ U y (ev i) :=
    fun i => ((((contDiff_trunc t h.smooth).continuous_fderiv two_ne_zero).clm_apply
      continuous_const).mul (hci i)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (ev i)).mul_left
  have hpt : ∀ y, Real.exp (-(U y / t)) * ‖fderiv ℝ U y‖ ^ 2 =
      ∑ i, fderiv ℝ (trunc t U) y (ev i) * fderiv ℝ U y (ev i) := by
    intro y
    rw [norm_fderiv_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_trunc ht h.smooth, _root_.smul_apply, smul_eq_mul]; ring
  constructor
  · simp_rw [hpt]
    exact integrable_finsetSum _ fun i _ => hI i
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => hI i]
  have h1 := integral_mul_lap ((contDiff_trunc t h.smooth).of_le (by norm_num)) h.smooth hc
  have hw0 : ∀ y, 0 ≤ trunc t U y := fun y => mul_nonneg ht.le (sub_nonneg.2
    (Real.exp_le_one_iff.2 (by have := div_nonneg (h.nonneg y) ht.le; linarith)))
  have hw1 : ∀ y, trunc t U y ≤ t := fun y => by
    have := Real.exp_pos (-(U y / t))
    unfold trunc; nlinarith
  have hwc := (contDiff_trunc t h.smooth).continuous
  have h2 : -∫ y, trunc t U y * Δ U y ≤ ∫ y, t * κ y := by
    rw [← integral_neg]
    refine integral_mono (((hwc.mul (continuous_lap h.smooth)).integrable_of_hasCompactSupport
      (hasCompactSupport_lap hc).mul_left).neg) (h.integrable.const_mul t) fun y => ?_
    nlinarith [mul_nonneg (hw0 y) (h.sigma_nonneg y),
      mul_le_mul_of_nonneg_right (hw1 y) (h.kappa_nonneg y)]
  rw [integral_const_mul] at h2
  nlinarith [h.mass]

/-- The bound for the part `{U < t}`. -/
theorem IsAdm.low (h : IsAdm c R U κ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y in {y | U y < t}, ‖∇ U y‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp 1 * t) := by
  obtain ⟨h1, h2⟩ := h.energy ht
  have hm : MeasurableSet {y | U y < t} := (isOpen_lt h.smooth.continuous continuous_const).measurableSet
  calc _ ≤ ∫⁻ y in {y | U y < t}, ENNReal.ofReal (Real.exp 1 *
        (Real.exp (-(U y / t)) * ‖fderiv ℝ U y‖ ^ 2)) := by
        refine setLIntegral_mono' hm fun y hy => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_gradient]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
        have : U y / t < 1 := (div_lt_one ht).2 hy
        linarith
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp 1 * (Real.exp (-(U y / t)) * ‖fderiv ℝ U y‖ ^ 2)) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, Real.exp 1 * (Real.exp (-(U y / t)) * ‖fderiv ℝ U y‖ ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal (h1.const_mul _) (Eventually.of_forall fun y => by
          positivity)).symm
    _ ≤ _ := by
        rw [integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le)

/-- The Cauchy-Schwarz inequality for integrals of nonnegative functions. -/
lemma lintegral_mul_le_sqrt {μ : Measure (Eu n)} {f g : Eu n → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) :
    ∫⁻ y, f y * g y ∂μ ≤ (∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, g y ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simpa using this

lemma measurable_gradient (hU : ContDiff ℝ 2 U) : Measurable fun y => ‖∇ U y‖ₑ := by
  have : Continuous (∇ U) :=
    (toDual ℝ (Eu n)).symm.continuous.comp (hU.continuous_fderiv two_ne_zero)
  exact this.enorm.measurable

/-- The part `{U < t}` with a density `ρ`. -/
theorem IsAdm.low_density (h : IsAdm c R U κ) {t : ℝ} (ht : 0 < t) {ρ : Eu n → ℝ≥0∞}
    (hρ : Measurable ρ) :
    ∫⁻ y in {y | U y < t}, ρ y * ‖∇ U y‖ₑ ≤
      (∫⁻ y, ρ y ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (Real.exp 1 * t) ^ (1 / 2 : ℝ) := by
  refine (lintegral_mul_le_sqrt hρ.aemeasurable (measurable_gradient h.smooth).aemeasurable).trans ?_
  gcongr
  · exact Measure.restrict_le_self
  · exact h.low ht

/-- The bound for the volume of `{t ≤ U}`. -/
theorem exists_volume_bound (hn : 2 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ (c : Eu n) (R : ℝ) (U κ : Eu n → ℝ),
    0 < R → IsAdm c R U κ → ∀ t, 0 < t →
      volume {y | t ≤ U y} ≤ ENNReal.ofReal ((C * √(R / t)) ^ (2 * n / (n - 1) : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  set p : ℝ≥0 := (2 * n / (n + 1) : ℝ).toNNReal with hp
  set q : ℝ := 2 * n / (n - 1) with hq
  have hq0 : 0 < q := by positivity
  have hpc : (p : ℝ) = 2 * n / (n + 1) := Real.coe_toNNReal _ (by positivity)
  have hqc : (q.toNNReal : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have hp1 : 1 ≤ p := by
    rw [← NNReal.coe_le_coe, hpc, NNReal.coe_one, one_le_div (by positivity)]; linarith
  have hp2 : (p : ℝ≥0∞) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, hpc,
      div_le_iff₀ (by positivity)]
    push_cast; linarith
  set A : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Eu n)) p with hA
  set ω : ℝ≥0∞ := volume (ball (0 : Eu n) 1) with hω
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  set D : ℝ := A * ω.toReal ^ (1 / (2 * n) : ℝ) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 * (D + 1), by positivity, fun c R U κ hR h t ht => ?_⟩
  set u := trunc t U with hu
  have husm : ContDiff ℝ 1 u := (contDiff_trunc t h.smooth).of_le (by norm_num)
  have hu0 : ∀ z ∉ closedBall c R, u z = 0 := fun z hz => by simp [hu, trunc, h.support z hz]
  have huc : HasCompactSupport u := HasCompactSupport.intro (isCompact_closedBall c R) hu0
  have h1 : eLpNorm u q.toNNReal volume ≤ A * eLpNorm (fderiv ℝ u) p volume := by
    refine eLpNorm_le_eLpNorm_fderiv_of_eq volume husm huc hp1 (by simp; omega) ?_
    rw [hqc, NNReal.coe_inv, hpc, finrank_euclideanSpace_fin, hq]
    field_simp; ring
  have hdm : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (husm.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have h2 : eLpNorm (fderiv ℝ u) 2 volume ≤ ENNReal.ofReal (√t) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdm]
    have h3 : ∫⁻ y, ‖fderiv ℝ u y‖ₑ ^ (2 : ℝ≥0∞).toReal ≤ ENNReal.ofReal t := by
      calc _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(U y / t)) * ‖fderiv ℝ U y‖ ^ 2) := by
            refine lintegral_mono fun y => ?_
            have hy : 0 ≤ U y / t := div_nonneg (h.nonneg y) ht.le
            rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ← ofReal_norm,
              ← ENNReal.ofReal_pow (norm_nonneg _), hu, fderiv_trunc ht h.smooth, norm_smul,
              Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            have h4 : Real.exp (-(U y / t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
            nlinarith [Real.exp_pos (-(U y / t))]
        _ = ENNReal.ofReal (∫ y, Real.exp (-(U y / t)) * ‖fderiv ℝ U y‖ ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal (h.energy ht).1 (Eventually.of_forall fun y => by
              positivity)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (h.energy ht).2
    refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  have h3 : eLpNorm (fderiv ℝ u) p volume ≤
      ENNReal.ofReal (√t) * ENNReal.ofReal (√R * ω.toReal ^ (1 / (2 * n) : ℝ)) := by
    have hsupp : Function.support (fderiv ℝ u) ⊆ closedBall c R := by
      refine (support_fderiv_subset ℝ).trans (closure_minimal ?_ isClosed_closedBall)
      intro z hz
      by_contra h'
      exact hz (hu0 z h')
    rw [← eLpNorm_restrict_eq_of_support_subset hdm hsupp]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2 hdm.restrict).trans (mul_le_mul' ?_ ?_)
    · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h2
    · rw [Measure.restrict_apply_univ, Measure.addHaar_closedBall _ _ hR.le,
        finrank_euclideanSpace_fin, ENNReal.coe_toReal, hpc, ENNReal.toReal_ofNat, ← hω,
        ← ENNReal.ofReal_toReal hωt, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      rw [show (1 / (2 * n / (n + 1)) - 1 / 2 : ℝ) = 1 / (2 * n) by field_simp; ring,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_natCast,
        ← Real.rpow_mul hR.le, Real.sqrt_eq_rpow]
      rw [show (n * (1 / (2 * n)) : ℝ) = 1 / 2 by field_simp]
  have h4 : eLpNorm u q.toNNReal volume ≤ ENNReal.ofReal (D * (√t * √R)) := by
    refine (h1.trans (mul_le_mul_right h3 _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul A.coe_nonneg]
    congr 1; rw [hD]; ring
  have hqn : (q.toNNReal : ℝ≥0∞) ≠ 0 := by simpa using hq0
  have h5 := mul_meas_ge_le_pow_eLpNorm' (volume : Measure (Eu n)) hqn ENNReal.coe_ne_top (f := u)
    (ENNReal.ofReal (t / 2))
  rw [ENNReal.coe_toReal, hqc] at h5
  have h6 : {y | t ≤ U y} ⊆ {y | ENNReal.ofReal (t / 2) ≤ ‖u y‖ₑ} := by
    intro y hy
    have h7 : t / 2 ≤ u y := by
      have h8 : Real.exp (-(U y / t)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by
        have : 1 ≤ U y / t := (one_le_div ht).2 hy
        linarith)
      have h9 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
      rw [hu, trunc]; nlinarith
    rw [mem_ofPred_eq, Real.enorm_eq_ofReal (by linarith)]
    exact ENNReal.ofReal_le_ofReal h7
  have h8 : ENNReal.ofReal (t / 2) ^ q * volume {y | t ≤ U y} ≤
      ENNReal.ofReal (D * (√t * √R)) ^ q :=
    ((mul_le_mul_right (measure_mono h6) _).trans h5).trans (ENNReal.rpow_le_rpow h4 hq0.le)
  have ht2 : (0 : ℝ) < t / 2 := by positivity
  have h9 : ENNReal.ofReal (t / 2) ^ q ≠ 0 := by
    rw [ENNReal.ofReal_rpow_of_pos ht2]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h10 : ENNReal.ofReal (t / 2) ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl h9) (Or.inl h10),
    ← ENNReal.div_rpow_of_nonneg _ _ hq0.le, ← ENNReal.ofReal_div_of_pos ht2,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le] at h8
  refine h8.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hq0.le))
  have h11 : D * (√t * √R) / (t / 2) = 2 * D * √(R / t) := by
    rw [Real.sqrt_div hR.le]
    have := Real.sqrt_pos.2 ht
    field_simp
    rw [Real.sq_sqrt ht.le]
  rw [h11]
  gcongr
  linarith

/-- The bound for the part `{T ≤ U}`. -/
theorem exists_high (hn : 2 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ (c : Eu n) (R : ℝ) (U κ : Eu n → ℝ),
    0 < R → IsAdm c R U κ → ∀ T, 0 < T → ∫⁻ y in {y | T ≤ U y}, ‖∇ U y‖ₑ ≤
      ENNReal.ofReal (C * R ^ (1 / 2 + 1 / (2 * (n - 1)) : ℝ) * T ^ (-(1 / (2 * (n - 1))) : ℝ)) := by
  obtain ⟨C, hC, hV⟩ := exists_volume_bound hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  set b : ℝ := 1 / (2 * (n - 1)) with hb
  have hb0 : 0 < b := by positivity
  set E : ℝ := C ^ (1 + 2 * b) * √(2 * Real.exp 1) with hE
  have hE0 : 0 < E := by positivity
  set θ : ℝ := 2 ^ (-b) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨E * (1 - θ)⁻¹, mul_pos hE0 (inv_pos.2 (sub_pos.2 hθ1)), fun c R U κ hR h T hT => ?_⟩
  have hUc := h.smooth.continuous
  have layer : ∀ t, 0 < t → ∫⁻ y in {y | t ≤ U y ∧ U y < 2 * t}, ‖∇ U y‖ₑ ≤
      ENNReal.ofReal (E * R ^ (1 / 2 + b) * t ^ (-b)) := by
    intro t ht
    have h1 := h.low_density (t := 2 * t) (by positivity)
      (ρ := {y | t ≤ U y}.indicator 1)
      (measurable_one.indicator (isClosed_le continuous_const hUc).measurableSet)
    have h2 : ∫⁻ y in {y | t ≤ U y ∧ U y < 2 * t}, ‖∇ U y‖ₑ ≤
        ∫⁻ y in {y | U y < 2 * t}, {y | t ≤ U y}.indicator 1 y * ‖∇ U y‖ₑ := by
      refine le_trans (le_of_eq ?_) (lintegral_mono_set (fun y hy => hy.2 :
        {y | t ≤ U y ∧ U y < 2 * t} ⊆ {y | U y < 2 * t}))
      refine setLIntegral_congr_fun ((isClosed_le continuous_const hUc).measurableSet.inter
        (isOpen_lt hUc continuous_const).measurableSet) fun y hy => ?_
      rw [indicator_of_mem (show y ∈ {y | t ≤ U y} from hy.1), Pi.one_apply, one_mul]
    have h3 : ∫⁻ y, ({y | t ≤ U y}.indicator (1 : Eu n → ℝ≥0∞) y) ^ 2 = volume {y | t ≤ U y} := by
      rw [← lintegral_indicator_one (isClosed_le continuous_const hUc).measurableSet]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ {y | t ≤ U y}
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy]
    rw [h3] at h1
    refine h2.trans (h1.trans ((mul_le_mul_left (ENNReal.rpow_le_rpow (hV c R U κ hR h t ht)
      (by norm_num)) _).trans (le_of_eq ?_)))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_mul (by positivity),
      show (2 * n / (n - 1) * (1 / 2) : ℝ) = 1 + 2 * b by rw [hb]; field_simp; ring,
      Real.mul_rpow hC.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 * (1 + 2 * b) : ℝ) = 1 / 2 + b by ring, Real.div_rpow hR.le ht.le,
      show Real.exp 1 * (2 * t) = 2 * Real.exp 1 * t by ring,
      Real.mul_rpow (by positivity) ht.le, hE, Real.sqrt_eq_rpow, Real.rpow_add ht (1 / 2) b,
      Real.rpow_neg ht.le]
    have := Real.rpow_pos_of_pos ht (1 / 2)
    have := Real.rpow_pos_of_pos ht b
    field_simp
  have hcov : {y | T ≤ U y} ⊆ ⋃ j : ℕ, {y | T * 2 ^ j ≤ U y ∧ U y < 2 * (T * 2 ^ j)} := by
    intro y hy
    obtain ⟨j, h1, h2⟩ := exists_nat_pow_near ((one_le_div hT).2 hy) one_lt_two
    refine mem_iUnion.2 ⟨j, ?_, ?_⟩
    · rw [le_div_iff₀ hT] at h1; linarith
    · rw [div_lt_iff₀ hT, pow_succ] at h2; linarith
  refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
  have hs : HasSum (fun j : ℕ => E * R ^ (1 / 2 + b) * (T * 2 ^ j) ^ (-b))
      (E * (1 - θ)⁻¹ * R ^ (1 / 2 + b) * T ^ (-b)) := by
    convert (hasSum_geometric_of_lt_one hθ0.le hθ1).mul_left (E * R ^ (1 / 2 + b) * T ^ (-b)) using 1
    · ext j
      rw [Real.mul_rpow hT.le (by positivity), hθ, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm (j : ℝ)]
      ring
    · ring
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs.summable]
  exact ENNReal.tsum_le_tsum fun j => layer _ (by positivity)

/-- The bound for the part `{U < T}` without a density. -/
theorem IsAdm.low_volume (h : IsAdm c R U κ) {T : ℝ} (hT0 : 0 < T) :
    ∫⁻ y in {y | U y < T}, ‖∇ U y‖ₑ ≤ volume (closedBall c R) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (Real.exp 1 * T) ^ (1 / 2 : ℝ) := by
  have h1 := h.low_density hT0 (ρ := (closedBall c R).indicator 1)
    (measurable_one.indicator measurableSet_closedBall)
  have h2 : ∫⁻ y in {y | U y < T}, ‖∇ U y‖ₑ =
      ∫⁻ y in {y | U y < T}, (closedBall c R).indicator 1 y * ‖∇ U y‖ₑ := by
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ closedBall c R
    · simp [indicator_of_mem hy]
    · have : ∇ U y = 0 := gradient_eq_zero fun h' => hy (closure_minimal
        (fun z (hz : U z ≠ 0) => by_contra fun h'' => hz (h.support z h'')) isClosed_closedBall h')
      simp [this]
  have h3 : ∫⁻ y, ((closedBall c R).indicator (1 : Eu n → ℝ≥0∞) y) ^ 2 = volume (closedBall c R) := by
    rw [← lintegral_indicator_one measurableSet_closedBall]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ closedBall c R
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy]
  rw [h3] at h1
  rwa [h2]

/-- The bound for the whole integral. -/
theorem exists_total (hn : 2 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ (c : Eu n) (R : ℝ) (U κ : Eu n → ℝ),
    0 < R → IsAdm c R U κ → ∫⁻ y, ‖∇ U y‖ₑ ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, hH⟩ := exists_high hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  set ω : ℝ≥0∞ := volume (ball (0 : Eu n) 1) with hω
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨√(ω.toReal * Real.exp 1) + C, by positivity, fun c R U κ hR h => ?_⟩
  set T : ℝ := R ^ (2 - n : ℝ) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hR _
  have hUc := h.smooth.continuous
  have h4 : ∫⁻ y in {y | U y < T}, ‖∇ U y‖ₑ ≤ ENNReal.ofReal (√(ω.toReal * Real.exp 1) * R) := by
    refine (h.low_volume hT0).trans (le_of_eq ?_)
    rw [Measure.addHaar_closedBall _ _ hR.le, finrank_euclideanSpace_fin, ← hω,
      ← ENNReal.ofReal_toReal hωt, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.sqrt_eq_rpow]
    congr 1
    have h5 : R ^ n * T = R ^ 2 := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_add hR, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rw [show R ^ n * ω.toReal * (Real.exp 1 * T) = ω.toReal * Real.exp 1 * (R ^ n * T) by ring, h5,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
  have h5 := hH c R U κ hR h T hT0
  have h6 : R ^ (1 / 2 + 1 / (2 * (n - 1)) : ℝ) * T ^ (-(1 / (2 * (n - 1))) : ℝ) = R := by
    rw [hT, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
    conv_rhs => rw [← Real.rpow_one R]
    congr 1; field_simp; ring
  rw [mul_assoc, h6] at h5
  have hm : MeasurableSet {y | U y < T} := (isOpen_lt hUc continuous_const).measurableSet
  rw [← lintegral_add_compl _ hm, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add h4 (le_of_eq_of_le ?_ h5)
  congr 2
  ext y; simp

end FinelyOpenFinitePaths
