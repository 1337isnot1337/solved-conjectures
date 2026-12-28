import Conjectures.ErdosReddyReciprocal.Potential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The arcsine mixture

`mix ρ` is the law of `t * (1 + cos θ) / 2`, where `t` has density proportional to `t ^ (ρ - 1)` on
`(0, b)` and `θ` is uniform on the circle. Jensen's circular mean of `log ‖z - a‖` gives the
potential of each arcsine measure, and Fubini's theorem gives `pot ρ` as the potential of `mix ρ`.
-/

namespace ErdosReddyReciprocal

open Real MeasureTheory Set Filter
open scoped Topology Interval ENNReal

/-! ### The potential of one arcsine measure -/

lemma countable_cos_eq (c : ℝ) : {θ : ℝ | cos θ = c}.Countable := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℂ) ^ 2 - 1) (n := 2) (by norm_num)
  have h : ({(c : ℂ) + d, (c : ℂ) - d} : Set ℂ).Countable := (Set.toFinite _).countable
  refine (h.preimage_circleMap 0 one_ne_zero).mono fun θ hθ => ?_
  have e1 : circleMap 0 1 θ = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [circleMap, Complex.exp_mul_I]; simp
  have e2 : (Complex.cos θ : ℂ) = c := by
    rw [← Complex.ofReal_cos, show cos θ = c from hθ]
  have e3 := Complex.sin_sq_add_cos_sq (θ : ℂ)
  rw [e2] at e3
  have e4 : (Complex.sin θ * Complex.I - d) * (Complex.sin θ * Complex.I + d) = 0 := by
    linear_combination (Complex.sin (θ : ℂ)) ^ 2 * Complex.I_sq - hd - e3
  rw [mem_preimage, e1, e2, mem_insert_iff, mem_singleton_iff]
  rcases mul_eq_zero.1 e4 with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- The circular mean written with the two roots of `z ^ 2 - 2 * a * z + 1`. -/
lemma circle_log (k a : ℝ) (hk : 0 < k) (α β : ℂ) (h1 : α + β = 2 * a) (h2 : α * β = 1) :
    IntervalIntegrable (fun θ => log |k * (cos θ - a)|) volume 0 (2 * π) ∧
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, log |k * (cos θ - a)|
      = log (k / 2) + log⁺ ‖α‖ + log⁺ ‖β‖ := by
  have hα : CircleIntegrable (log ‖· - α‖) 0 1 := circleIntegrable_log_norm_sub_const 1
  have hβ : CircleIntegrable (log ‖· - β‖) 0 1 := circleIntegrable_log_norm_sub_const 1
  have hc : CircleIntegrable (fun _ : ℂ => log (k / 2)) 0 1 := circleIntegrable_const _ _ _
  have hsum := (hc.add hα).add hβ
  have key : ∀ θ, cos θ ≠ a → log |k * (cos θ - a)| = log (k / 2)
      + log ‖circleMap 0 1 θ - α‖ + log ‖circleMap 0 1 θ - β‖ := by
    intro θ hθ
    have hz : circleMap 0 1 θ = Complex.cos θ + Complex.sin θ * Complex.I := by
      rw [circleMap, Complex.exp_mul_I]; simp
    have hn : ‖circleMap 0 1 θ‖ = 1 := by simp
    have e3 := Complex.sin_sq_add_cos_sq (θ : ℂ)
    have e4 : (circleMap 0 1 θ - α) * (circleMap 0 1 θ - β)
        = circleMap 0 1 θ * ((2 * (cos θ - a) : ℝ) : ℂ) := by
      push_cast
      rw [hz]
      linear_combination -(Complex.cos θ + Complex.sin θ * Complex.I) * h1 + h2
        + (Complex.sin (θ : ℂ)) ^ 2 * Complex.I_sq - e3
    have e5 : ‖circleMap 0 1 θ - α‖ * ‖circleMap 0 1 θ - β‖ = 2 * |cos θ - a| := by
      rw [← norm_mul, e4, norm_mul, hn, one_mul, Complex.norm_real, norm_eq_abs, abs_mul]
      norm_num
    have h0 : 0 < |cos θ - a| := abs_pos.2 (sub_ne_zero.2 hθ)
    have hne : ‖circleMap 0 1 θ - α‖ * ‖circleMap 0 1 θ - β‖ ≠ 0 := by rw [e5]; positivity
    rw [add_assoc, ← log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), e5,
      ← log_mul (by positivity) (by positivity), abs_mul, abs_of_pos hk]
    congr 1; ring
  have hae : (fun θ => log |k * (cos θ - a)|) =ᵐ[volume] fun θ => log (k / 2)
      + log ‖circleMap 0 1 θ - α‖ + log ‖circleMap 0 1 θ - β‖ := by
    have : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∉ {θ : ℝ | cos θ = a} :=
      measure_eq_zero_iff_ae_notMem.1 ((countable_cos_eq a).measure_zero _)
    filter_upwards [this] with θ hθ using key θ hθ
  refine ⟨IntervalIntegrable.congr_ae hsum (ae_restrict_of_ae hae.symm), ?_⟩
  rw [intervalIntegral.integral_congr_ae (hae.mono fun θ h _ => h)]
  have e := circleAverage_fun_add (hc.add hα) hβ
  have e' := circleAverage_fun_add hc hα
  rw [circleAverage_log_norm_sub_const_eq_posLog] at e e'
  rw [circleAverage_const] at e'
  have e2 : circleAverage ((fun _ : ℂ => log (k / 2)) + (log ‖· - α‖)) 0 1
      = log (k / 2) + log⁺ ‖α‖ := e'
  rw [e2] at e
  rw [← e, circleAverage_def, smul_eq_mul]
  rfl

lemma arcsine_potential {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    IntervalIntegrable (fun θ => log |x - t * (1 + cos θ) / 2|) volume 0 (2 * π) ∧
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, log |x - t * (1 + cos θ) / 2| = arc x t := by
  have hf : (fun θ => log |x - t * (1 + cos θ) / 2|)
      = fun θ => log |t / 2 * (cos θ - (2 * x / t - 1))| := by
    funext θ
    rw [← abs_neg]; congr 2; field_simp; ring
  rw [hf]
  have e4 : t / 2 / 2 = t / 4 := by ring
  rcases le_or_gt x t with h | h
  · have hr : 0 ≤ 1 - (2 * x / t - 1) ^ 2 := by
      have h1 : 2 * x / t ≤ 2 := by rw [div_le_iff₀ ht]; linarith
      have h2 : 0 ≤ 2 * x / t := by positivity
      nlinarith
    generalize 2 * x / t - 1 = a at *
    have hsq := sq_sqrt hr
    have hn : ∀ s : ℝ, s ^ 2 = 1 - a ^ 2 → ‖(a : ℂ) + s * Complex.I‖ = 1 := by
      intro s hs
      rw [Complex.norm_add_mul_I, show a ^ 2 + s ^ 2 = 1 by linarith, sqrt_one]
    have h3 := hn (√(1 - a ^ 2)) hsq
    have h4 := hn (-√(1 - a ^ 2)) (by rw [neg_sq]; exact hsq)
    have h5 := circle_log (t / 2) a (half_pos ht) ((a : ℂ) + (√(1 - a ^ 2) : ℝ) * Complex.I)
      ((a : ℂ) + (-√(1 - a ^ 2) : ℝ) * Complex.I) (by push_cast; ring) (by
        have : ((√(1 - a ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (a : ℂ) ^ 2 := by exact_mod_cast hsq
        push_cast
        linear_combination this - ((√(1 - a ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq)
    refine ⟨h5.1, ?_⟩
    rw [h5.2, h3, h4, arc_of_le ht.le h, e4]; simp
  · have hx0 : 0 < x := ht.trans h
    have hP : 0 < √x := sqrt_pos.2 hx0
    have hq : 0 < √(x - t) := sqrt_pos.2 (by linarith)
    have eP : √x ^ 2 = x := sq_sqrt hx
    have eq : √(x - t) ^ 2 = x - t := sq_sqrt (by linarith)
    set r := 2 * √x * √(x - t) / t with hrdef
    set a := 2 * x / t - 1 with hadef
    have hr : 0 < r := by positivity
    have hr2 : (a + r) * (a - r) = 1 := by
      rw [hrdef, hadef]; field_simp
      linear_combination -4 * √(x - t) ^ 2 * eP - 4 * x * eq
    have ha : 1 < a := by rw [hadef, lt_sub_iff_add_lt, lt_div_iff₀ ht]; linarith
    have h1 : 1 < a + r := by linarith
    have h2 : 0 < a - r := by
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a + r) (not_lt.1 hc)
      linarith
    have h3 : a - r ≤ 1 := by nlinarith
    have h5 := circle_log (t / 2) a (half_pos ht) ((a + r : ℝ) : ℂ) ((a - r : ℝ) : ℂ)
      (by push_cast; ring) (by exact_mod_cast hr2)
    refine ⟨h5.1, ?_⟩
    have p1 : log⁺ ‖((a + r : ℝ) : ℂ)‖ = log (a + r) := by
      rw [Complex.norm_real, norm_eq_abs, abs_of_pos (by linarith)]
      exact posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h1.le)
    have p2 : log⁺ ‖((a - r : ℝ) : ℂ)‖ = 0 := by
      rw [Complex.norm_real, norm_eq_abs, posLog_eq_zero_iff, abs_abs, abs_of_pos h2]; exact h3
    rw [h5.2, p1, p2, e4, add_zero, ← log_mul (by positivity) (by positivity), arc_of_ge h.le]
    have h6 : (2 : ℝ) * log ((√x + √(x - t)) / 2) = log (((√x + √(x - t)) / 2) ^ 2) := by
      rw [log_pow]; norm_num
    rw [h6]; congr 1
    rw [hrdef, hadef]; field_simp
    linear_combination -4 * eP - 4 * eq

/-! ### The mixture -/

/-- The density of the mixing parameter on `(0, b)`. -/
noncomputable def mixDensity (ρ t : ℝ) : ℝ := (edge ρ ^ ρ)⁻¹ * (ρ * t ^ (ρ - 1))

/-- The law of the mixing parameter. -/
noncomputable def lawT (ρ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 (edge ρ))).withDensity fun t => ENNReal.ofReal (mixDensity ρ t)

/-- The uniform law of the angle. -/
noncomputable def lawAngle : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))

/-- The arcsine mixture from which the interpolation nodes are taken. -/
noncomputable def mix (ρ : ℝ) : Measure ℝ :=
  ((lawT ρ).prod lawAngle).map fun p => p.1 * (1 + cos p.2) / 2

variable {ρ : ℝ}

lemma measurable_mixDensity : Measurable (mixDensity ρ) :=
  ((measurable_id.pow_const _).const_mul ρ).const_mul _

lemma measurable_point : Measurable fun p : ℝ × ℝ => p.1 * (1 + cos p.2) / 2 := by fun_prop

lemma mixDensity_nonneg (hρ : 0 < ρ) {t : ℝ} (ht : 0 < t) : 0 ≤ mixDensity ρ t := by
  have := rpow_pos_of_pos (edge_pos hρ) ρ
  have := rpow_pos_of_pos ht (ρ - 1)
  unfold mixDensity; positivity

lemma ae_lawT : ∀ᵐ t ∂lawT ρ, t ∈ Ioc 0 (edge ρ) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

lemma integral_lawT (hρ : 0 < ρ) (f : ℝ → ℝ) :
    ∫ t, f t ∂lawT ρ = (edge ρ ^ ρ)⁻¹ * ∫ t in (0 : ℝ)..edge ρ, ρ * t ^ (ρ - 1) * f t := by
  rw [lawT, integral_withDensity_eq_integral_toReal_smul₀
    measurable_mixDensity.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le (edge_pos hρ).le,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mixDensity_nonneg hρ ht.1), mixDensity]; ring

lemma integrable_lawT (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t => ρ * t ^ (ρ - 1) * f t) volume 0 (edge ρ)) :
    Integrable f (lawT ρ) := by
  rw [lawT, integrable_withDensity_iff_integrable_smul₀'
    measurable_mixDensity.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (edge_pos hρ).le).1
    (hf.const_mul (edge ρ ^ ρ)⁻¹)).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mixDensity_nonneg hρ ht.1), mixDensity]; ring

lemma isProbabilityMeasure_lawT (hρ : 0 < ρ) : IsProbabilityMeasure (lawT ρ) := by
  have hb := edge_pos hρ
  have hi : IntervalIntegrable (fun t : ℝ => ρ * t ^ (ρ - 1) * 1) volume 0 (edge ρ) := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul ρ
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (lawT ρ) := integrable_lawT hρ hi
  have hfin : IsFiniteMeasure (lawT ρ) := (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h1
  have h2 := integral_lawT hρ fun _ => 1
  have h3 : ∫ t in (0 : ℝ)..edge ρ, ρ * t ^ (ρ - 1) * 1 = edge ρ ^ ρ := by
    simp only [mul_one]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, zero_rpow hρ.ne', sub_zero]
    field_simp
  rw [h3, inv_mul_cancel₀ (rpow_pos_of_pos hb ρ).ne', integral_const, smul_eq_mul, mul_one] at h2
  exact ⟨by rw [← ofReal_measureReal, h2, ENNReal.ofReal_one]⟩

instance : IsProbabilityMeasure lawAngle := by
  constructor
  rw [lawAngle, Measure.smul_apply, Measure.restrict_apply_univ, volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

lemma isProbabilityMeasure_mix (hρ : 0 < ρ) : IsProbabilityMeasure (mix ρ) := by
  have := isProbabilityMeasure_lawT hρ
  exact (Measure.isProbabilityMeasure_map_iff measurable_point.aemeasurable).2 inferInstance

lemma integral_lawAngle (f : ℝ → ℝ) :
    ∫ θ, f θ ∂lawAngle = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ := by
  rw [lawAngle, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity), smul_eq_mul]

lemma integrable_lawAngle {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (2 * π)) :
    Integrable f lawAngle :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 hf).smul_measure
    ENNReal.ofReal_ne_top

lemma ae_mix (hρ : 0 < ρ) : ∀ᵐ y ∂mix ρ, y ∈ Icc 0 (edge ρ) := by
  have := isProbabilityMeasure_lawT hρ
  refine (ae_map_iff measurable_point.aemeasurable measurableSet_Icc).2 ?_
  have h : ∀ᵐ p ∂(lawT ρ).prod lawAngle, p.1 ∈ Ioc 0 (edge ρ) :=
    Measure.quasiMeasurePreserving_fst.ae ae_lawT
  filter_upwards [h] with p hp
  have h1 := neg_one_le_cos p.2
  have h2 := cos_le_one p.2
  constructor <;> nlinarith [hp.1, hp.2]

lemma nullSingleton_mix (hρ : 0 < ρ) : NullSingletonClass (mix ρ) := by
  have := isProbabilityMeasure_lawT hρ
  refine ⟨fun y => ?_⟩
  rw [mix, Measure.map_apply measurable_point (measurableSet_singleton y),
    Measure.measure_prod_null (measurable_point (measurableSet_singleton y))]
  filter_upwards [ae_lawT] with t ht
  have h1 : (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ => p.1 * (1 + cos p.2) / 2) ⁻¹' {y}))
      ⊆ {θ : ℝ | cos θ = 2 * y / t - 1} := by
    intro θ hθ
    simp only [mem_preimage, mem_singleton_iff] at hθ
    have := ht.1.ne'
    rw [mem_ofPred_eq, ← hθ]; field_simp; ring
  have h2 : lawAngle ≪ volume :=
    (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
  exact measure_mono_null h1 (h2 ((countable_cos_eq _).measure_zero _))

/-- The logarithm is integrable against the mixture, and its integral is `pot`. -/
lemma mix_potential (hρ : 0 < ρ) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun y => log |x - y|) (mix ρ) ∧ ∫ y, log |x - y| ∂mix ρ = pot ρ x := by
  have hprob := isProbabilityMeasure_lawT hρ
  have hb := edge_pos hρ
  have hm : Measurable fun y : ℝ => log |x - y| := by fun_prop
  have hm2 : Measurable fun p : ℝ × ℝ => log |x - p.1 * (1 + cos p.2) / 2| := by fun_prop
  have hI : ∀ t ∈ Ioc 0 (edge ρ), Integrable (fun θ => log |x - t * (1 + cos θ) / 2|) lawAngle ∧
      ∫ θ, log |x - t * (1 + cos θ) / 2| ∂lawAngle = arc x t := by
    intro t ht
    have := arcsine_potential hx ht.1
    exact ⟨integrable_lawAngle this.1, by rw [integral_lawAngle]; exact this.2⟩
  have harc : Integrable (arc x) (lawT ρ) := integrable_lawT hρ (intervalIntegrable_arc hρ hx hb)
  have hK : ∀ t ∈ Ioc 0 (edge ρ), ∀ θ, log |x - t * (1 + cos θ) / 2| ≤ x + edge ρ := by
    intro t ht θ
    refine (log_le_self (abs_nonneg _)).trans ?_
    have h1 := neg_one_le_cos θ
    have h2 := cos_le_one θ
    rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
  have h1 : Integrable (fun p : ℝ × ℝ => (x + edge ρ) - log |x - p.1 * (1 + cos p.2) / 2|)
      ((lawT ρ).prod lawAngle) := by
    refine (integrable_prod_iff (measurable_const.sub hm2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_lawT] with t ht using (integrable_const _).sub (hI t ht).1
    · refine ((integrable_const (x + edge ρ)).sub harc).congr ?_
      filter_upwards [ae_lawT] with t ht
      have : ∀ θ, ‖(x + edge ρ) - log |x - t * (1 + cos θ) / 2|‖
          = (x + edge ρ) - log |x - t * (1 + cos θ) / 2| := fun θ => by
        rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hK t ht θ))]
      simp only [this, Pi.sub_apply]
      rw [integral_sub (integrable_const _) (hI t ht).1, (hI t ht).2]
      simp
  have h2 : Integrable (fun p : ℝ × ℝ => log |x - p.1 * (1 + cos p.2) / 2|)
      ((lawT ρ).prod lawAngle) := by
    refine ((integrable_const (x + edge ρ)).sub h1).congr (Eventually.of_forall fun p => ?_)
    simp
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable measurable_point.aemeasurable).2 h2, ?_⟩
  rw [mix, integral_map measurable_point.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ h2, pot, ← integral_arc hρ hx hb, ← integral_lawT hρ]
  refine integral_congr_ae ?_
  filter_upwards [ae_lawT] with t ht using (hI t ht).2

end ErdosReddyReciprocal
