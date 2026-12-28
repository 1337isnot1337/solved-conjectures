import Conjectures.KrooRateSmoothBodies.Near
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The integral operator

The kernel is integrated over the shell against `f (z / p z)`. The comparison function
`radial (x - z) + radial (x + z)` is integrated over the whole space, and by translation invariance
its integral `2 Γ` does not depend on `x`.
-/

open Set Metric MeasureTheory Module

namespace KrooRateSmoothBodies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma integrable_weight_zero : Integrable (fun v : E ↦ ((1 + ‖v‖) ^ (finrank ℝ E + 1))⁻¹) μ := by
  have h := integrable_one_add_norm (E := E) (μ := μ) (r := (finrank ℝ E + 1 : ℕ))
    (by push_cast; linarith)
  refine h.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  change (1 + ‖v‖) ^ (-((finrank ℝ E + 1 : ℕ) : ℝ)) = _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma weight_eq (m : ℕ) (v : E) : weight (finrank ℝ E + 1) m v =
    (fun v : E ↦ ((1 + ‖v‖) ^ (finrank ℝ E + 1))⁻¹) ((2 * m + 1 : ℝ) • v) := by
  change _ = ((1 + ‖(2 * m + 1 : ℝ) • v‖) ^ (finrank ℝ E + 1))⁻¹
  rw [weight, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma integrable_weight (m : ℕ) : Integrable (weight (F := E) (finrank ℝ E + 1) m) μ := by
  rw [show weight (F := E) (finrank ℝ E + 1) m = _ from funext (weight_eq m)]
  exact (integrable_weight_zero μ).comp_smul (by positivity)

lemma integral_weight (m : ℕ) : ∫ v, weight (F := E) (finrank ℝ E + 1) m v ∂μ =
    ((2 * m + 1 : ℝ) ^ finrank ℝ E)⁻¹ * ∫ v : E, ((1 + ‖v‖) ^ (finrank ℝ E + 1))⁻¹ ∂μ := by
  rw [show weight (F := E) (finrank ℝ E + 1) m = _ from funext (weight_eq m),
    Measure.integral_comp_smul, abs_of_pos (by positivity), smul_eq_mul]

lemma integrable_radial (ρ r₀ : ℝ) (j m : ℕ) : Integrable (radial (F := E) ρ r₀ j m) μ := by
  have h : Continuous fun v : E ↦ ker m (‖v‖ / (4 * ρ)) ^ j :=
    ((continuous_ker m).comp (continuous_norm.div_const _)).pow j
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₀)).integrable_indicator
    measurableSet_closedBall

/-- The lower bound for the normalising constant. -/
lemma le_integral_radial {ρ r₀ : ℝ} (hr : 0 < r₀) (hρ : r₀ ≤ ρ) {j : ℕ} (hj : Even j) (m : ℕ) :
    (1 / 2) ^ j * (r₀ ^ finrank ℝ E * μ.real (closedBall (0 : E) 1)) *
      ((2 * m + 1 : ℝ) ^ finrank ℝ E)⁻¹ ≤ ∫ v : E, radial ρ r₀ j m v ∂μ := by
  have hρ0 : 0 < ρ := hr.trans_le hρ
  have hM : (1 : ℝ) ≤ 2 * m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hM0 : (0 : ℝ) < 2 * m + 1 := by linarith
  set s := r₀ / (2 * m + 1) with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : μ.real (closedBall (0 : E) s) = s ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_closedBall' μ _ hs0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have h2 : ∫ v : E, (closedBall (0 : E) s).indicator (fun _ ↦ ((1 / 2) ^ j : ℝ)) v ∂μ =
      μ.real (closedBall (0 : E) s) * (1 / 2) ^ j := by
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  calc _ = μ.real (closedBall (0 : E) s) * (1 / 2) ^ j := by rw [h1, hs, div_pow]; ring
    _ ≤ _ := by
      rw [← h2]
      refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (measure_closedBall_lt_top).ne)) (integrable_radial μ ρ r₀ j m)
        fun v ↦ ?_
      by_cases hv : ‖v‖ ≤ s
      · have hsr : s ≤ r₀ := div_le_self hr.le hM
        rw [indicator_of_mem (by simpa using hv), radial_of_le (hv.trans hsr)]
        refine pow_le_pow_left₀ (by norm_num) (half_le_ker (by positivity) m ?_) j
        rw [← mul_div_assoc, div_le_one (by positivity)]
        have : (2 * m + 1) * ‖v‖ ≤ r₀ := by
          rw [hs, le_div_iff₀ hM0] at hv; linarith
        linarith
      · rw [indicator_of_notMem (by simpa using hv)]
        exact indicator_nonneg (fun _ _ ↦ hj.pow_nonneg _) _

section shell

variable {K : Set E} {ν : E → E →L[ℝ] ℝ} {L ρ B : ℝ} (h : IsBody K ν L ρ B)
include h

omit [MeasurableSpace E] [BorelSpace E] in
lemma isCompact_shell : IsCompact (shell K) := by
  have hc := continuous_gauge h.convex h.nhds
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
    ((isBounded_closedBall (x := (0 : E)) (r := ρ * (3 / 2))).subset fun z hz ↦ ?_)
  rw [mem_closedBall_zero_iff]
  exact (h.norm_le z).trans (mul_le_mul_of_nonneg_left hz.2 h.ρ_pos.le)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuousOn_integrand {f : E → ℝ} (hf : ContinuousOn f (frontier K)) (R : ℝ) (e j m : ℕ)
    (x : E) : ContinuousOn (fun z ↦ f ((gauge K z)⁻¹ • z) * kernel K ν R e j m x z) (shell K) := by
  have hc := continuous_gauge h.convex h.nhds
  have h0 : ∀ z ∈ shell K, 0 < gauge K z := fun z hz ↦ lt_of_lt_of_le (by norm_num) hz.1
  have h1 : ContinuousOn (fun z ↦ (gauge K z)⁻¹ • z) (shell K) :=
    (hc.continuousOn.inv₀ fun z hz ↦ (h0 z hz).ne').smul continuousOn_id
  have h2 : MapsTo (fun z ↦ (gauge K z)⁻¹ • z) (shell K) (frontier K) :=
    fun z hz ↦ h.proj_mem (h0 z hz)
  have h3 : ContinuousOn (coef K ν x) (shell K) :=
    (h.normal.cont.comp h1 h2).clm_apply continuousOn_const
  have h4 : ContinuousOn (fun z ↦ cheb (‖x - coef K ν x z • z‖ ^ 2 / R ^ 2) (coef K ν x z ^ 2) m)
      (shell K) := (continuous_cheb m).comp_continuousOn
    ((((continuousOn_const.sub (h3.smul continuousOn_id)).norm.pow 2).div_const _).prodMk
      (h3.pow 2))
  exact (hf.comp h1 h2).mul ((h3.pow e).mul ((h4.div_const _).pow j))

lemma integrableOn_integrand {f : E → ℝ} (hf : ContinuousOn f (frontier K)) (R : ℝ) (e j m : ℕ)
    (x : E) :
    IntegrableOn (fun z ↦ f ((gauge K z)⁻¹ • z) * kernel K ν R e j m x z) (shell K) μ :=
  (continuousOn_integrand h hf R e j m x).integrableOn_compact (isCompact_shell h)

/-- The normalised integral operator approximates even Lipschitz functions with an error of order
`1 / M`, where `M = 2 m + 1`. -/
theorem operator_bound {j : ℕ} (hj : finrank ℝ E + 3 ≤ j) (hje : Even j) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e m : ℕ), Even e → j ≤ e →
      (e + 2 * m * j : ℕ) ≤ κ * (2 * m + 1) → ∃ γ : ℝ, ∀ (A l : ℝ), 0 ≤ l → ∀ f : E → ℝ,
      ContinuousOn f (frontier K) →
      (∀ x ∈ frontier K, |f x| ≤ A) →
      (∀ x ∈ frontier K, ∀ y ∈ frontier K, |f x - f y| ≤ l * ‖x - y‖) →
      (∀ x ∈ frontier K, f (-x) = f x) → ∀ x ∈ frontier K,
      |f x - γ * ∫ z in shell K, f ((gauge K z)⁻¹ • z) * kernel K ν (4 * ρ) e j m x z ∂μ| ≤
        C * (A + l) / (2 * m + 1) := by
  obtain ⟨r₀, hr⟩ := exists_isSmall h.L_nonneg h.ρ_pos h.B_pos
  obtain ⟨C, hC, hbound⟩ := pointwise_bound h hr (k := finrank ℝ E + 1) (by lia : _ ≤ j) hκ
  set I := ∫ v : E, ((1 + ‖v‖) ^ (finrank ℝ E + 1))⁻¹ ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v ↦ by positivity
  set c := (1 / 2 : ℝ) ^ j * (r₀ ^ finrank ℝ E * μ.real (closedBall (0 : E) 1)) with hc
  have hr0 := hr.pos
  have hball : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' (measure_closedBall_lt_top).ne
  have hc0 : 0 < c := by positivity
  refine ⟨C * I / c, by positivity, fun e m he hj' hdeg ↦ ?_⟩
  set Γ := ∫ v : E, radial ρ r₀ j m v ∂μ with hΓ
  set M : ℝ := (2 * m + 1) with hM
  have hM0 : 0 < M := by positivity
  have hΓc : c * (M ^ finrank ℝ E)⁻¹ ≤ Γ := le_integral_radial μ hr0 hr.h4 hje m
  have hΓ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓc
  refine ⟨(2 * Γ)⁻¹, fun A l hl f hfc hf hlip heven x hx ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf x hx)
  have hb := hbound e m he hj' hdeg A l hl f hf hlip heven x hx
  have hms : MeasurableSet (shell K) := (isCompact_shell h).measurableSet
  have i1 := (integrableOn_integrand μ h hfc (4 * ρ) e j m x).integrable_indicator hms
  have i2 : Integrable (fun z ↦ radial ρ r₀ j m (x - z)) μ :=
    (integrable_radial μ ρ r₀ j m).comp_sub_left x
  have i3 : Integrable (fun z ↦ radial ρ r₀ j m (x + z)) μ :=
    (integrable_radial μ ρ r₀ j m).comp_add_left x
  have i4 : Integrable (fun z ↦ weight (finrank ℝ E + 1) m (x - z)) μ :=
    (integrable_weight μ m).comp_sub_left x
  have i5 : Integrable (fun z ↦ weight (finrank ℝ E + 1) m (x + z)) μ :=
    (integrable_weight μ m).comp_add_left x
  have i6 : Integrable (fun z ↦ f x * (radial ρ r₀ j m (x - z) + radial ρ r₀ j m (x + z))) μ :=
    (i2.add i3).const_mul (f x)
  have e1 : ∫ z, f x * (radial ρ r₀ j m (x - z) + radial ρ r₀ j m (x + z)) ∂μ =
      f x * (2 * Γ) := by
    rw [integral_const_mul, integral_add i2 i3, integral_sub_left_eq_self (radial ρ r₀ j m) μ x,
      integral_add_left_eq_self (radial ρ r₀ j m) x, two_mul]
  have e2 : ∫ z, (weight (finrank ℝ E + 1) m (x - z) + weight (finrank ℝ E + 1) m (x + z)) ∂μ =
      2 * ((M ^ finrank ℝ E)⁻¹ * I) := by
    rw [integral_add i4 i5, integral_sub_left_eq_self (weight (finrank ℝ E + 1) m) μ x,
      integral_add_left_eq_self (weight (finrank ℝ E + 1) m) x, integral_weight]; ring
  have i7 : Integrable (fun z ↦ C * (A + l) / M *
      (weight (finrank ℝ E + 1) m (x - z) + weight (finrank ℝ E + 1) m (x + z))) μ :=
    (i4.add i5).const_mul _
  simp_rw [← Real.norm_eq_abs] at hb
  have key := norm_integral_le_of_norm_le i7 (Filter.Eventually.of_forall hb)
  rw [integral_sub i1 i6, e1, integral_indicator hms, integral_const_mul, e2,
    Real.norm_eq_abs, abs_sub_comm] at key
  set J := ∫ z in shell K, f ((gauge K z)⁻¹ • z) * kernel K ν (4 * ρ) e j m x z ∂μ with hJ
  have e3 : f x - (2 * Γ)⁻¹ * J = (2 * Γ)⁻¹ * (f x * (2 * Γ) - J) := by field_simp
  rw [e3, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (2 * Γ)⁻¹ * (C * (A + l) / M * (2 * ((M ^ finrank ℝ E)⁻¹ * I))) := by gcongr
    _ = C * (A + l) / M * I * (M ^ finrank ℝ E)⁻¹ * Γ⁻¹ := by field_simp
    _ ≤ C * (A + l) / M * I * (M ^ finrank ℝ E)⁻¹ * (c * (M ^ finrank ℝ E)⁻¹)⁻¹ := by gcongr
    _ = _ := by field_simp

end shell

end KrooRateSmoothBodies
