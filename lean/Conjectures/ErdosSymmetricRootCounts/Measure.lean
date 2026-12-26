import Conjectures.ErdosSymmetricRootCounts.Upper
import Conjectures.ErdosSymmetricRootCounts.Balayage
import Conjectures.ErdosSymmetricRootCounts.Cells
import Conjectures.ErdosSymmetricRootCounts.Inner
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The limit measure above the Chebyshev density

The density `sig N D α b` on `(b,1)`, the potential of the measure it completes, and the bounds
for its deficit below `b`.
-/

namespace ErdosSymmetricRootCounts

open Real MeasureTheory
open scoped Interval

/-! ### The outer density -/

/-- The numerator of the outer density. The `max` only makes it continuous everywhere. -/
noncomputable def mden (D α b y : ℝ) : ℝ :=
  1 - 2 * D / π * ∫ θ in (0 : ℝ)..α,
    sqrt ((b - sin θ ^ 2) * (1 - sin θ ^ 2)) / (max b y - sin θ ^ 2)

/-- The outer density. -/
noncomputable def sig (N D α b y : ℝ) : ℝ :=
  N / 2 * (mden D α b y / (π * sqrt ((y - b) * (1 - y))))

/-- The data of the construction: `b = (sin α / sin (π / (2 D)))²`. -/
structure Par (D α b : ℝ) : Prop where
  D1 : 1 < D
  α0 : 0 < α
  α2 : α ≤ 1 / 2
  b0 : sin α ^ 2 < b
  b4 : b ≤ 1 / 4
  eq : sqrt b * sin (π / (2 * D)) = sin α

namespace Par

variable {D α b : ℝ}

lemma b_pos (h : Par D α b) : 0 < b := (sq_nonneg _).trans_lt h.b0

lemma b_lt_one (h : Par D α b) : b < 1 := h.b4.trans_lt (by norm_num)

lemma γ_mem (h : Par D α b) : π / (2 * D) ∈ Set.Ioo 0 (π / 2) := by
  have hpi := pi_pos
  have hD := h.D1
  exact ⟨by positivity, div_lt_div_of_pos_left hpi two_pos (by linarith)⟩

lemma cos_pos' (h : Par D α b) : 0 < cos (π / (2 * D)) := by
  have := h.γ_mem
  exact cos_pos_of_mem_Ioo ⟨by linarith [this.1, pi_pos], this.2⟩

lemma s_mem (h : Par D α b) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 α) :
    0 ≤ sin θ ^ 2 ∧ sin θ ^ 2 ≤ sin α ^ 2 ∧ sin θ ^ 2 < b := by
  have hpi := two_le_pi
  have hα := h.α2
  have h1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
  have h2 : sin θ ≤ sin α :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) (by linarith) hθ.2
  have h3 := pow_le_pow_left₀ h1 h2 2
  exact ⟨sq_nonneg _, h3, h3.trans_lt h.b0⟩

lemma continuousOn_integrand (h : Par D α b) :
    Continuous fun p : ℝ × ℝ => sqrt ((b - sin (max 0 (min p.2 α)) ^ 2) *
      (1 - sin (max 0 (min p.2 α)) ^ 2)) / (max b p.1 - sin (max 0 (min p.2 α)) ^ 2) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
  have h1 := h.s_mem (θ := max 0 (min p.2 α))
    ⟨le_max_left _ _, max_le h.α0.le (min_le_right _ _)⟩
  have := le_max_left b p.1
  exact (sub_pos.2 (h1.2.2.trans_le this)).ne'

lemma continuous_mden (h : Par D α b) : Continuous (mden D α b) := by
  have e : mden D α b = fun y => 1 - 2 * D / π * ∫ θ in (0 : ℝ)..α,
      sqrt ((b - sin (max 0 (min θ α)) ^ 2) * (1 - sin (max 0 (min θ α)) ^ 2)) /
        (max b y - sin (max 0 (min θ α)) ^ 2) := by
    funext y
    unfold mden
    congr 2
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le h.α0.le] at hθ
    simp only [min_eq_left hθ.2, max_eq_right hθ.1]
  rw [e]
  refine continuous_const.sub (continuous_const.mul ?_)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    h.continuousOn_integrand 0 α

/-- `∫_0^α sqrt ((1-s)/(b-s)) dθ = π / (2 D)`. -/
lemma integral_sqrt_div (h : Par D α b) :
    ∫ θ in (0 : ℝ)..α, cos θ / sqrt (b - sin θ ^ 2) = π / (2 * D) := by
  have hb := h.b_pos
  have hsb : 0 < sqrt b := sqrt_pos.2 hb
  have hγ := h.γ_mem
  have hpi := two_le_pi
  have key : ∀ θ ∈ Set.uIcc 0 α, HasDerivAt (fun θ => arcsin (sin θ / sqrt b))
      (cos θ / sqrt (b - sin θ ^ 2)) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le h.α0.le] at hθ
    have h1 := h.s_mem hθ
    have h2 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, h.α2])
    have h3 : sin θ < sqrt b := by
      rw [lt_sqrt h2]
      exact h1.2.2
    have h4 : sin θ / sqrt b < 1 := (div_lt_one hsb).2 h3
    have h5 : 0 ≤ sin θ / sqrt b := div_nonneg h2 hsb.le
    have d := (Real.hasDerivAt_arcsin (x := sin θ / sqrt b) (by linarith) h4.ne).comp θ
      ((hasDerivAt_sin θ).div_const (sqrt b))
    refine d.congr_deriv ?_
    have h6 : sqrt (1 - (sin θ / sqrt b) ^ 2) = sqrt (b - sin θ ^ 2) / sqrt b := by
      rw [div_pow, sq_sqrt hb.le, one_sub_div hb.ne', sqrt_div' _ hb.le]
    have h7 : 0 < sqrt (b - sin θ ^ 2) := sqrt_pos.2 (sub_pos.2 h1.2.2)
    rw [h6]
    field_simp
  have hint : IntervalIntegrable (fun θ => cos θ / sqrt (b - sin θ ^ 2)) volume 0 α := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun θ hθ => ?_)
    rw [Set.uIcc_of_le h.α0.le] at hθ
    exact (sqrt_pos.2 (sub_pos.2 (h.s_mem hθ).2.2)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key hint, sin_zero, zero_div, arcsin_zero,
    sub_zero]
  have e : sin α / sqrt b = sin (π / (2 * D)) := by
    rw [← h.eq, mul_div_cancel_left₀ _ hsb.ne']
  rw [e, arcsin_sin (by linarith [hγ.1, pi_pos]) hγ.2.le]

/-- The density vanishes at `b`, with a quantitative two-sided bound. -/
lemma mden_bounds (h : Par D α b) {y : ℝ} (hy : b ≤ y) :
    (y - b) / y ≤ mden D α b y ∧ mden D α b y ≤ (y - b) / (cos (π / (2 * D)) ^ 2 * y) := by
  have hb := h.b_pos
  have hy0 : 0 < y := hb.trans_le hy
  have hD := h.D1
  have hpi := pi_pos
  have hq := h.cos_pos'
  set f : ℝ → ℝ := fun θ => cos θ / sqrt (b - sin θ ^ 2) with hf
  have hfi : IntervalIntegrable f volume 0 α := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun θ hθ => ?_)
    rw [Set.uIcc_of_le h.α0.le] at hθ
    exact (sqrt_pos.2 (sub_pos.2 (h.s_mem hθ).2.2)).ne'
  have hfv : ∫ θ in (0 : ℝ)..α, f θ = π / (2 * D) := h.integral_sqrt_div
  set k : ℝ → ℝ := fun θ =>
    sqrt ((b - sin θ ^ 2) * (1 - sin θ ^ 2)) / (y - sin θ ^ 2) with hk
  have hki : IntervalIntegrable k volume 0 α := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun θ hθ => ?_)
    rw [Set.uIcc_of_le h.α0.le] at hθ
    exact (sub_pos.2 ((h.s_mem hθ).2.2.trans_le hy)).ne'
  have e : mden D α b y = 2 * D / π * ∫ θ in (0 : ℝ)..α, (f θ - k θ) := by
    rw [intervalIntegral.integral_sub hfi hki, hfv, mden, max_eq_right hy]
    have : 2 * D / π * (π / (2 * D)) = 1 := by
      field_simp
    rw [mul_sub, this]
  have pt : ∀ θ ∈ Set.Icc 0 α, (y - b) / y * f θ ≤ f θ - k θ ∧
      f θ - k θ ≤ (y - b) / (cos (π / (2 * D)) ^ 2 * y) * f θ := by
    intro θ hθ
    obtain ⟨s0, sa, sb⟩ := h.s_mem hθ
    set s := sin θ ^ 2 with hs
    have hcos : 0 ≤ cos θ := by
      refine cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], ?_⟩
      linarith [hθ.2, h.α2, two_le_pi]
    have h1s : 1 - s = cos θ ^ 2 := by rw [hs]; linear_combination -(sin_sq_add_cos_sq θ)
    have hbs : 0 < b - s := sub_pos.2 sb
    have hys : 0 < y - s := by linarith
    have hf0 : 0 ≤ f θ := div_nonneg hcos (sqrt_nonneg _)
    have e1 : f θ - k θ = (y - b) / (y - s) * f θ := by
      have h2 : sqrt ((b - s) * (1 - s)) = sqrt (b - s) * cos θ := by
        rw [h1s, sqrt_mul hbs.le, sqrt_sq hcos]
      have h3 := mul_self_sqrt hbs.le
      have h4 : sqrt (b - s) ≠ 0 := (sqrt_pos.2 hbs).ne'
      simp only [hf, hk, ← hs]
      rw [h2]
      field_simp
      rw [sq_sqrt hbs.le]
      ring
    have hsq : s ≤ sin (π / (2 * D)) ^ 2 * y := by
      have h5 : sin α ^ 2 = b * sin (π / (2 * D)) ^ 2 := by
        rw [← h.eq, mul_pow, sq_sqrt hb.le]
      have h6 := mul_le_mul_of_nonneg_right hy (sq_nonneg (sin (π / (2 * D))))
      linarith
    have hqy : cos (π / (2 * D)) ^ 2 * y ≤ y - s := by
      have h7 := sin_sq_add_cos_sq (π / (2 * D))
      have h8 : cos (π / (2 * D)) ^ 2 * y = y - sin (π / (2 * D)) ^ 2 * y := by
        linear_combination y * h7
      linarith
    have hyb : 0 ≤ y - b := sub_nonneg.2 hy
    rw [e1]
    exact ⟨mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hyb hys (by linarith)) hf0,
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hyb
        (mul_pos (pow_pos hq 2) hy0) hqy) hf0⟩
  have hbound : ∀ c : ℝ, 2 * D / π * ∫ θ in (0 : ℝ)..α, c * f θ = c := by
    intro c
    rw [intervalIntegral.integral_const_mul, hfv]
    field_simp
  have hpos : 0 ≤ 2 * D / π := by positivity
  rw [e]
  constructor
  · refine (hbound _).symm.trans_le (mul_le_mul_of_nonneg_left ?_ hpos)
    exact intervalIntegral.integral_mono_on h.α0.le (hfi.const_mul _) (hfi.sub hki)
      fun θ hθ => (pt θ hθ).1
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hpos) (hbound _).le
    exact intervalIntegral.integral_mono_on h.α0.le (hfi.sub hki) (hfi.const_mul _)
      fun θ hθ => (pt θ hθ).2

/-! ### Change of variables `y = ybal b φ` -/

lemma image_ybal (hb : b < 1) : ybal b '' Set.Ioo 0 π = Set.Ioo b 1 := by
  have hr : (0 : ℝ) < (1 - b) / 2 := by linarith
  ext y
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have h1 : cos φ < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hφ.2.le hφ.1
    have h2 : -1 < cos φ := by
      rw [← cos_pi]
      exact cos_lt_cos_of_nonneg_of_le_pi hφ.1.le le_rfl hφ.2
    have h3 := mul_lt_mul_of_pos_left h1 hr
    have h4 := mul_lt_mul_of_pos_left h2 hr
    unfold ybal
    constructor <;> linarith
  · intro hy
    set c := (y - (1 + b) / 2) / ((1 - b) / 2) with hc
    have h1 : -1 < c := by
      rw [hc, lt_div_iff₀ hr]
      linarith [hy.1]
    have h2 : c < 1 := by
      rw [hc, div_lt_one hr]
      linarith [hy.2]
    refine ⟨arccos c, ⟨arccos_pos.2 h2, arccos_lt_pi.2 h1⟩, ?_⟩
    have h3 : (1 - b) / 2 * c = y - (1 + b) / 2 := by rw [hc, mul_div_cancel₀ _ hr.ne']
    rw [ybal, cos_arccos h1.le h2.le, h3]
    ring

lemma sqrt_ybal (hb : b < 1) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) :
    sqrt ((ybal b φ - b) * (1 - ybal b φ)) = (1 - b) / 2 * sin φ := by
  have h1 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.1.le hφ.2.le
  have e : (ybal b φ - b) * (1 - ybal b φ) = ((1 - b) / 2 * sin φ) ^ 2 := by
    unfold ybal
    linear_combination -((1 - b) / 2) ^ 2 * sin_sq_add_cos_sq φ
  rw [e, sqrt_sq (mul_nonneg (by linarith) h1)]

/-- Integrals against the arcsine density on `(b,1)`. -/
lemma cov (hb : b < 1) (g : ℝ → ℝ)
    (hg : IntervalIntegrable (fun φ => g (ybal b φ)) volume 0 π) :
    IntervalIntegrable (fun y => g y / (π * sqrt ((y - b) * (1 - y)))) volume b 1 ∧
      ∫ y in b..1, g y / (π * sqrt ((y - b) * (1 - y))) =
        (∫ φ in (0 : ℝ)..π, g (ybal b φ)) / π := by
  have hpi := pi_pos
  have hr : (0 : ℝ) < (1 - b) / 2 := by linarith
  have hder : ∀ φ ∈ Set.Ioo 0 π,
      HasDerivWithinAt (ybal b) (-((1 - b) / 2 * sin φ)) (Set.Ioo 0 π) φ := by
    intro φ _
    have := ((hasDerivAt_cos φ).const_mul ((1 - b) / 2)).const_add ((1 + b) / 2)
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn (ybal b) (Set.Ioo 0 π) := by
    intro x hx y hy e
    have h1 : (1 - b) / 2 * cos x = (1 - b) / 2 * cos y := add_left_cancel e
    exact injOn_cos (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy)
      (mul_left_cancel₀ hr.ne' h1)
  set F : ℝ → ℝ := fun y => g y / (π * sqrt ((y - b) * (1 - y))) with hF
  have key : ∀ φ ∈ Set.Ioo 0 π,
      |-((1 - b) / 2 * sin φ)| • F (ybal b φ) = g (ybal b φ) / π := by
    intro φ hφ
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have h1 : 0 < (1 - b) / 2 * sin φ := mul_pos hr hs
    rw [abs_neg, abs_of_pos h1, smul_eq_mul, hF]
    simp only
    rw [sqrt_ybal hb hφ]
    field_simp
  have hg' : IntegrableOn (fun φ => g (ybal b φ) / π) (Set.Ioo 0 π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le] at hg
    exact hg.div_const _
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj F).2
    (hg'.congr_fun (fun φ hφ => (key φ hφ).symm) measurableSet_Ioo)
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj F
  rw [image_ybal hb] at h1 h2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 h1, ?_⟩
  rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo, h2,
    setIntegral_congr_fun measurableSet_Ioo key, integral_div,
    intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]

/-! ### Balayage of the central interval -/

lemma mden_ybal (h : Par D α b) {φ : ℝ} :
    mden D α b (ybal b φ) =
      1 - 2 * D / π * ∫ θ in (0 : ℝ)..α, pois (rho b (sin θ ^ 2)) φ := by
  have hb := h.b_lt_one
  have hy : b ≤ ybal b φ := by
    have h1 := mul_le_mul_of_nonneg_left (neg_one_le_cos φ) (show 0 ≤ (1 - b) / 2 by linarith)
    unfold ybal
    linarith
  unfold mden
  congr 2
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le h.α0.le] at hθ
  obtain ⟨s0, _, sb⟩ := h.s_mem hθ
  simp only [max_eq_right hy]
  exact sqrt_div_ybal_sub hb s0 sb φ

/-- The Poisson parameters of the central points stay away from `1`, continuously in `θ`. -/
lemma continuous_pois_rho (h : Par D α b) :
    Continuous fun p : ℝ × ℝ => pois (rho b (sin (max 0 (min p.1 α)) ^ 2)) p.2 := by
  have hmem : ∀ t : ℝ, max 0 (min t α) ∈ Set.Icc 0 α := fun t =>
    ⟨le_max_left _ _, max_le h.α0.le (min_le_right _ _)⟩
  have hρ : Continuous fun t : ℝ => rho b (sin (max 0 (min t α)) ^ 2) := by
    have hal : Continuous fun t : ℝ => al b (sin (max 0 (min t α)) ^ 2) := by
      unfold al
      refine Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
      have := (h.s_mem (hmem t)).2.2
      linarith [h.b4]
    unfold rho
    refine Continuous.div (continuous_const.sub hal) (continuous_const.add hal) fun t => ?_
    have h1 : 0 ≤ al b (sin (max 0 (min t α)) ^ 2) := sqrt_nonneg _
    linarith
  have hρ' := hρ.comp (continuous_fst (X := ℝ) (Y := ℝ))
  refine Continuous.div ?_ ?_ fun p => ?_
  · exact continuous_const.sub (hρ'.pow 2)
  · exact (continuous_const.add ((continuous_const.mul hρ').mul
      (continuous_cos.comp continuous_snd))).add (hρ'.pow 2)
  · have h1 := h.s_mem (hmem p.1)
    exact (pois_den_pos (abs_rho_lt h.b_lt_one h1.1 h1.2.2) p.2).ne'

/-- Exchange of the two integrations. -/
lemma integral_swap_pois (h : Par D α b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 π) :
    IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..π, pois (rho b (sin θ ^ 2)) φ * f φ) volume 0 α ∧
      ∫ φ in (0 : ℝ)..π, (∫ θ in (0 : ℝ)..α, pois (rho b (sin θ ^ 2)) φ) * f φ =
        ∫ θ in (0 : ℝ)..α, ∫ φ in (0 : ℝ)..π, pois (rho b (sin θ ^ 2)) φ * f φ := by
  have hpi := pi_pos.le
  have hα := h.α0.le
  set P : ℝ × ℝ → ℝ := fun p => pois (rho b (sin (max 0 (min p.1 α)) ^ 2)) p.2 with hP
  have hPc : Continuous P := h.continuous_pois_rho
  have hPe : ∀ θ ∈ Set.Icc 0 α, ∀ φ, pois (rho b (sin θ ^ 2)) φ = P (θ, φ) := by
    intro θ hθ φ
    simp only [hP, min_eq_left hθ.2, max_eq_right hθ.1]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc 0 α ×ˢ Set.Icc 0 π) hPc.continuousOn
  have hfm : Integrable f (volume.restrict (Set.Ioc 0 π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).1 hf
  have hint : Integrable (fun p : ℝ × ℝ => P p * f p.2)
      ((volume.restrict (Set.Ioc 0 α)).prod (volume.restrict (Set.Ioc 0 π))) := by
    refine Integrable.bdd_mul (c := C) (Integrable.comp_snd hfm _) hPc.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact hC p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
  have e1 : Set.EqOn (fun θ => ∫ φ in Set.Ioc 0 π, P (θ, φ) * f φ)
      (fun θ => ∫ φ in (0 : ℝ)..π, pois (rho b (sin θ ^ 2)) φ * f φ) (Set.Ioc 0 α) := by
    intro θ hθ
    simp only
    rw [intervalIntegral.integral_of_le hpi]
    exact setIntegral_congr_fun measurableSet_Ioc fun φ _ => by
      rw [hPe θ (Set.Ioc_subset_Icc_self hθ)]
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα]
    exact Integrable.congr hint.integral_prod_left
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => e1 hθ)
  · have e2 : ∀ φ : ℝ, (∫ θ in (0 : ℝ)..α, pois (rho b (sin θ ^ 2)) φ) * f φ =
        ∫ θ in Set.Ioc 0 α, P (θ, φ) * f φ := by
      intro φ
      rw [integral_mul_const, intervalIntegral.integral_of_le hα]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun θ hθ =>
        hPe θ (Set.Ioc_subset_Icc_self hθ) φ
    simp only [e2]
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hα,
      ← integral_integral_swap (f := fun θ φ => P (θ, φ) * f φ) hint]
    exact setIntegral_congr_fun measurableSet_Ioc e1

lemma integral_mden (h : Par D α b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 π) :
    ∫ φ in (0 : ℝ)..π, f φ * mden D α b (ybal b φ) =
      (∫ φ in (0 : ℝ)..π, f φ) - 2 * D / π *
        ∫ θ in (0 : ℝ)..α, ∫ φ in (0 : ℝ)..π, pois (rho b (sin θ ^ 2)) φ * f φ := by
  have hm : IntervalIntegrable (fun φ => f φ * mden D α b (ybal b φ)) volume 0 π := by
    refine hf.mul_continuousOn (Continuous.continuousOn ?_)
    exact h.continuous_mden.comp (by unfold ybal; fun_prop)
  have e : ∀ φ : ℝ, (∫ θ in (0 : ℝ)..α, pois (rho b (sin θ ^ 2)) φ) * f φ =
      (f φ - f φ * mden D α b (ybal b φ)) / (2 * D / π) := by
    intro φ
    have hD := h.D1
    have hpi := pi_pos
    have h0 : 2 * D / π ≠ 0 := (div_pos (by linarith) hpi).ne'
    rw [h.mden_ybal, eq_div_iff h0]
    ring
  have h2 := (h.integral_swap_pois hf).2
  rw [intervalIntegral.integral_congr fun φ _ => e φ, intervalIntegral.integral_div,
    intervalIntegral.integral_sub hf hm] at h2
  have hD := h.D1
  have h0 : 2 * D / π ≠ 0 := (div_pos (by linarith) pi_pos).ne'
  rw [← h2]
  field_simp
  ring

/-! ### The density as a density -/

lemma sig_eq (N y : ℝ) :
    sig N D α b y = N / 2 * mden D α b y / (π * sqrt ((y - b) * (1 - y))) := by
  unfold sig
  ring

lemma dens (h : Par D α b) {N q₀ : ℝ} (hN : 0 < N) (hq₀ : 0 < q₀) (hq : q₀ ≤ cos (π / (2 * D))) :
    Dens b (N / (2 * π)) (1 / q₀ ^ 2) (sig N D α b) := by
  have hpi := pi_pos
  have hb := h.b_pos
  have hb1 := h.b_lt_one
  have key : ∀ y ∈ Set.Ioo b 1,
      N / (2 * π) * wden b y = N / 2 * ((y - b) / y) / (π * sqrt ((y - b) * (1 - y))) := by
    intro y hy
    have h1 : 0 < y - b := sub_pos.2 hy.1
    have h2 : 0 < 1 - y := sub_pos.2 hy.2
    have hy0 : 0 < y := hb.trans hy.1
    have h3 := mul_self_sqrt h1.le
    have h4 := (sqrt_pos.2 h1).ne'
    have h5 := (sqrt_pos.2 h2).ne'
    unfold wden
    rw [sqrt_mul h1.le]
    field_simp
    rw [sq_sqrt h1.le]
  refine ⟨hb.le, hb1, div_pos hN (by positivity), ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (pow_pos hq₀ 2), one_mul]
    exact pow_le_one₀ hq₀.le (hq.trans (cos_le_one _))
  · intro y hy
    rw [key y hy, sig_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.mden_bounds hy.1.le).1
      (by positivity)) (mul_nonneg hpi.le (sqrt_nonneg _))
  · intro y hy
    have hy0 : 0 < y := hb.trans hy.1
    have h1 : 0 ≤ y - b := sub_nonneg.2 hy.1.le
    have h2 : (y - b) / (cos (π / (2 * D)) ^ 2 * y) ≤ 1 / q₀ ^ 2 * ((y - b) / y) := by
      rw [one_div, inv_mul_eq_div, div_div, mul_comm y]
      exact div_le_div_of_nonneg_left h1 (mul_pos (pow_pos hq₀ 2) hy0)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀.le hq 2) hy0.le)
    rw [mul_assoc, key y hy, sig_eq, mul_div_assoc', mul_left_comm (1 / q₀ ^ 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((h.mden_bounds hy.1.le).2.trans h2) (by positivity)) (mul_nonneg hpi.le (sqrt_nonneg _))
  · have h1 := (cov hb1 (fun y => N / 2 * mden D α b y) (by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul (h.continuous_mden.comp (by unfold ybal; fun_prop)))).1
    refine h1.congr fun y _ => ?_
    exact (sig_eq N y).symm

lemma mass (h : Par D α b) (N : ℝ) :
    ∫ y in b..1, sig N D α b y = N / 2 * (1 - 2 * D / π * α) := by
  have hpi := pi_pos
  have hb1 := h.b_lt_one
  have h1 := (cov hb1 (fun y => N / 2 * mden D α b y) (by
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul (h.continuous_mden.comp (by unfold ybal; fun_prop)))).2
  rw [intervalIntegral.integral_congr (g := fun y => N / 2 * mden D α b y /
    (π * sqrt ((y - b) * (1 - y)))) fun y _ => sig_eq N y, h1,
    intervalIntegral.integral_const_mul]
  have h2 := h.integral_mden (f := fun _ => 1) intervalIntegrable_const
  simp only [one_mul, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  have h3 : ∫ θ in (0 : ℝ)..α, ∫ φ in (0 : ℝ)..π, pois (rho b (sin θ ^ 2)) φ = α * π := by
    rw [intervalIntegral.integral_congr (g := fun _ => π), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    intro θ hθ
    rw [Set.uIcc_of_le h.α0.le] at hθ
    obtain ⟨s0, _, sb⟩ := h.s_mem hθ
    exact integral_pois (abs_rho_lt hb1 s0 sb)
  rw [h2, h3]
  field_simp

/-! ### The potential -/

/-- The potential of the limit measure, at the point `X` with `x = X²`. -/
noncomputable def upot (D α b x : ℝ) : ℝ :=
  2 * D / π * (∫ θ in (0 : ℝ)..α, log |x - sin θ ^ 2|) +
    (∫ φ in (0 : ℝ)..π, log |x - ybal b φ| * mden D α b (ybal b φ)) / π

lemma intervalIntegrable_log_sin_sq (x c d : ℝ) :
    IntervalIntegrable (fun θ => log |x - sin θ ^ 2|) volume c d := by
  have h : AnalyticOnNhd ℝ (fun θ => x - sin θ ^ 2) Set.univ := fun θ _ =>
    analyticAt_const.sub (analyticAt_sin.pow 2)
  exact MeromorphicOn.intervalIntegrable_log_norm (h.mono (Set.subset_univ _)).meromorphicOn

lemma intervalIntegrable_log_ybal (x c d : ℝ) :
    IntervalIntegrable (fun φ => log |x - ybal b φ|) volume c d := by
  have h : AnalyticOnNhd ℝ (fun φ => x - ybal b φ) Set.univ := fun φ _ => by
    unfold ybal
    exact analyticAt_const.sub (analyticAt_const.add (analyticAt_const.mul analyticAt_cos))
  exact MeromorphicOn.intervalIntegrable_log_norm (h.mono (Set.subset_univ _)).meromorphicOn

lemma integrable_log_sig (h : Par D α b) (N x : ℝ) :
    IntervalIntegrable (fun y => log |x - y| * sig N D α b y) volume b 1 ∧
      ∫ y in b..1, log |x - y| * sig N D α b y =
        N / 2 * ((∫ φ in (0 : ℝ)..π, log |x - ybal b φ| * mden D α b (ybal b φ)) / π) := by
  have hb1 := h.b_lt_one
  have hi : IntervalIntegrable
      (fun φ => log |x - ybal b φ| * (N / 2 * mden D α b (ybal b φ))) volume 0 π := by
    refine (intervalIntegrable_log_ybal x 0 π).mul_continuousOn (Continuous.continuousOn ?_)
    exact continuous_const.mul (h.continuous_mden.comp (by unfold ybal; fun_prop))
  have h1 := cov hb1 (fun y => log |x - y| * (N / 2 * mden D α b y)) hi
  have e : ∀ y : ℝ, log |x - y| * sig N D α b y =
      log |x - y| * (N / 2 * mden D α b y) / (π * sqrt ((y - b) * (1 - y))) := by
    intro y
    rw [sig_eq]
    ring
  refine ⟨h1.1.congr fun y _ => (e y).symm, ?_⟩
  rw [intervalIntegral.integral_congr fun y _ => e y, h1.2, mul_div_assoc',
    ← intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_congr fun φ _ => by ring

/-- The value of the potential on `[b,1]`. -/
noncomputable def ustar (D α b : ℝ) : ℝ :=
  log ((1 - b) / 2 / 2) - 2 * D / π * ∫ θ in (0 : ℝ)..α, log (rho b (sin θ ^ 2))

lemma intervalIntegrable_log_rho (h : Par D α b) :
    IntervalIntegrable (fun θ => log (rho b (sin θ ^ 2))) volume 0 α := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.log ?_ fun θ hθ => ?_)
  · have hal : ContinuousOn (fun θ => al b (sin θ ^ 2)) (Set.uIcc 0 α) := by
      unfold al
      refine ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ => ?_)
      rw [Set.uIcc_of_le h.α0.le] at hθ
      linarith [(h.s_mem hθ).2.2, h.b4]
    unfold rho
    refine ContinuousOn.div (continuousOn_const.sub hal) (continuousOn_const.add hal)
      fun θ _ => ?_
    have : 0 ≤ al b (sin θ ^ 2) := sqrt_nonneg _
    linarith
  · rw [Set.uIcc_of_le h.α0.le] at hθ
    obtain ⟨s0, _, sb⟩ := h.s_mem hθ
    exact (rho_facts h.b_lt_one s0 sb).1.ne'

/-- Sine of the central points misses a given `x` except at one angle. -/
lemma ae_sin_sq_ne (h : Par D α b) (x : ℝ) :
    ∀ᵐ θ : ℝ, θ ∈ Set.uIoc 0 α → x ≠ sin θ ^ 2 := by
  have hinj : Set.Subsingleton {θ : ℝ | θ ∈ Set.Icc 0 α ∧ sin θ ^ 2 = x} := by
    intro u hu v hv
    have hpi := two_le_pi
    have hα := h.α2
    have h1 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1.1 (by linarith [hu.1.2])
    have h2 : 0 ≤ sin v := sin_nonneg_of_nonneg_of_le_pi hv.1.1 (by linarith [hv.1.2])
    have h3 : sin u = sin v := by
      rw [← sqrt_sq h1, ← sqrt_sq h2, hu.2, hv.2]
    exact injOn_sin ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
      ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩ h3
  filter_upwards [hinj.countable.ae_notMem volume] with θ hθ hm e
  rw [Set.uIoc_of_le h.α0.le] at hm
  exact hθ ⟨Set.Ioc_subset_Icc_self hm, e.symm⟩

/-- The potential is constant on `[b,1]`. -/
lemma upot_eq (h : Par D α b) {x : ℝ} (hx : b ≤ x) (hx1 : x ≤ 1) :
    upot D α b x = ustar D α b := by
  have hpi := pi_pos
  have hb1 := h.b_lt_one
  have hr : (0 : ℝ) < (1 - b) / 2 := by linarith
  set κ := (x - (1 + b) / 2) / ((1 - b) / 2) with hκ
  have hI0 : ∫ φ in (0 : ℝ)..π, log |x - ybal b φ| = π * log ((1 - b) / 2 / 2) := by
    have h1 := (integral_pois_log_ge hb1 hx hx1 (ρ := 0) (by norm_num)).2
    have e : ∀ φ, pois 0 φ = 1 := fun φ => by simp [pois]
    simpa only [e, one_mul, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, mul_one] using h1
  have hIθ : ∀ θ ∈ Set.Icc 0 α,
      ∫ φ in (0 : ℝ)..π, pois (rho b (sin θ ^ 2)) φ * log |x - ybal b φ| =
        π * log (rho b (sin θ ^ 2)) + π * log |x - sin θ ^ 2| := by
    intro θ hθ
    obtain ⟨s0, _, sb⟩ := h.s_mem hθ
    have hρ := (rho_facts hb1 s0 sb).1
    have h1 := (integral_pois_log_ge hb1 hx hx1 (abs_rho_lt hb1 s0 sb)).2
    set s := sin θ ^ 2 with hs
    set ρ := rho b s with hρd
    have h2 : (1 - b) / 2 / 2 * (1 + 2 * ρ * κ + ρ ^ 2) = ρ * (x - s) := by
      have h3 := (rho_spec hb1 s0 sb).1
      rw [← hρd] at h3
      have h4 : (1 - b) / 2 * κ = x - (1 + b) / 2 := by rw [hκ, mul_div_cancel₀ _ hr.ne']
      conv_rhs => rw [h3]
      have h5 : ρ * (x - ((1 + b) / 2 - (1 - b) / 2 * ((ρ + ρ⁻¹) / 2))) =
          ρ * (x - (1 + b) / 2) + (1 - b) / 2 * ((ρ ^ 2 + 1) / 2) := by
        have := hρ.ne'
        field_simp
        ring
      rw [h5, ← h4]
      ring
    have h6 : 0 < x - s := by linarith
    rw [h1, h2, log_mul hρ.ne' h6.ne', abs_of_pos h6]
    ring
  have h1 := h.integral_mden (intervalIntegrable_log_ybal (b := b) x 0 π)
  have h2 : ∫ θ in (0 : ℝ)..α, ∫ φ in (0 : ℝ)..π,
      pois (rho b (sin θ ^ 2)) φ * log |x - ybal b φ| =
      π * (∫ θ in (0 : ℝ)..α, log (rho b (sin θ ^ 2))) +
        π * ∫ θ in (0 : ℝ)..α, log |x - sin θ ^ 2| := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h.intervalIntegrable_log_rho.const_mul _)
        ((intervalIntegrable_log_sin_sq _ _ _).const_mul _)]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le h.α0.le] at hθ
    exact hIθ θ hθ
  rw [upot, ustar, h1, h2, hI0]
  field_simp
  ring

/-- The deficit of the potential below `b`, as an integral over the central angles. -/
lemma ustar_sub_upot (h : Par D α b) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < b) :
    IntervalIntegrable (fun θ => log ((al b x + al b (sin θ ^ 2)) /
      |al b x - al b (sin θ ^ 2)|)) volume 0 α ∧
    ustar D α b - upot D α b x = log (rho b x) + 2 * D / π *
      ∫ θ in (0 : ℝ)..α, log ((al b x + al b (sin θ ^ 2)) / |al b x - al b (sin θ ^ 2)|) := by
  have hpi := pi_pos
  have hb1 := h.b_lt_one
  have hr : (0 : ℝ) < (1 - b) / 2 := by linarith
  set τ := rho b x with hτ
  have hτ0 : 0 < τ := (rho_facts hb1 hx0 hx).1
  have hτ1 : |τ| < 1 := abs_rho_lt hb1 hx0 hx
  set c := log ((1 - b) / 2 / (2 * τ)) with hc
  have habs : ∀ φ, log |x - ybal b φ| = log (ybal b φ - x) := by
    intro φ
    rw [← log_abs (ybal b φ - x), abs_sub_comm]
  have hI0 : ∫ φ in (0 : ℝ)..π, log |x - ybal b φ| = π * c := by
    have h1 := integral_pois_log_lt hb1 hx0 hx (ρ := 0) (by norm_num)
    have e : ∀ φ, pois 0 φ = 1 := fun φ => by simp [pois]
    simp only [e, one_mul, zero_mul, sub_zero, log_one, mul_zero, add_zero, ← hτ] at h1
    rw [intervalIntegral.integral_congr fun φ _ => habs φ, h1]
  have hIθ : ∀ θ ∈ Set.Icc 0 α,
      ∫ φ in (0 : ℝ)..π, pois (rho b (sin θ ^ 2)) φ * log |x - ybal b φ| =
        π * (c + 2 * log (1 - rho b (sin θ ^ 2) * τ)) := by
    intro θ hθ
    obtain ⟨s0, _, sb⟩ := h.s_mem hθ
    rw [intervalIntegral.integral_congr (g := fun φ => pois (rho b (sin θ ^ 2)) φ *
      log (ybal b φ - x)) fun φ _ => by simp only [habs] ]
    exact integral_pois_log_lt hb1 hx0 hx (abs_rho_lt hb1 s0 sb)
  have key : ∀ θ ∈ Set.Icc 0 α, x ≠ sin θ ^ 2 →
      log ((al b x + al b (sin θ ^ 2)) / |al b x - al b (sin θ ^ 2)|) =
        c + 2 * log (1 - rho b (sin θ ^ 2) * τ) - log |x - sin θ ^ 2| -
          log (rho b (sin θ ^ 2)) := by
    intro θ hθ hne
    obtain ⟨s0, _, sb⟩ := h.s_mem hθ
    set s := sin θ ^ 2 with hs
    set ρ := rho b s with hρd
    have hρ0 : 0 < ρ := (rho_facts hb1 s0 sb).1
    have hρ1 : ρ < 1 := (rho_facts hb1 s0 sb).2.1
    have hτ1' : τ < 1 := (rho_facts hb1 hx0 hx).2.1
    have h1 : 0 < 1 - ρ * τ := by
      have := mul_lt_mul_of_pos_right hρ1 hτ0
      linarith
    have hxs : x - s = (1 - b) / 2 * ((ρ - τ) * (1 - ρ * τ)) / (2 * ρ * τ) * (-1) := by
      have e1 := (rho_spec hb1 hx0 hx).1
      have e2 := (rho_spec hb1 s0 sb).1
      rw [← hτ] at e1
      rw [← hρd] at e2
      conv_lhs => rw [e1, e2]
      have := hρ0.ne'
      have := hτ0.ne'
      field_simp
      ring
    have hρτ : ρ - τ ≠ 0 := by
      intro e
      apply hne
      have : x - s = 0 := by rw [hxs, e]; simp
      linarith
    have halx : al b x = (1 - τ) / (1 + τ) := by
      have h2 := (al_facts hb1 hx0 hx).1
      rw [hτ, rho]
      field_simp
      ring
    have hals : al b s = (1 - ρ) / (1 + ρ) := by
      have h2 := (al_facts hb1 s0 sb).1
      rw [hρd, rho]
      field_simp
      ring
    have hsum : al b x + al b s = 2 * (1 - ρ * τ) / ((1 + τ) * (1 + ρ)) := by
      rw [halx, hals]
      field_simp
      ring
    have hdif : al b x - al b s = 2 * (ρ - τ) / ((1 + τ) * (1 + ρ)) := by
      rw [halx, hals]
      field_simp
      ring
    have hq : (al b x + al b s) / |al b x - al b s| = (1 - ρ * τ) / |ρ - τ| := by
      have h3 : 0 < (1 + τ) * (1 + ρ) := by positivity
      have h4 := (abs_pos.2 hρτ).ne'
      rw [hsum, hdif, abs_div, abs_of_pos h3, abs_mul, abs_two]
      field_simp
    have hxsa : |x - s| = (1 - b) / 2 / (2 * τ) * (|ρ - τ| * (1 - ρ * τ)) / ρ := by
      rw [hxs, mul_neg_one, abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos h1,
        abs_of_pos (mul_pos (mul_pos two_pos hρ0) hτ0)]
      field_simp
    have h5 := (abs_pos.2 hρτ)
    rw [hq, hxsa, log_div h1.ne' h5.ne', log_div (mul_pos (div_pos hr (by positivity))
      (mul_pos h5 h1)).ne' hρ0.ne', log_mul (div_pos hr (by positivity)).ne' (mul_pos h5 h1).ne',
      log_mul h5.ne' h1.ne', hc]
    ring
  have hswap := (h.integral_swap_pois (intervalIntegrable_log_ybal (b := b) x 0 π)).1
  have hJ : IntervalIntegrable (fun θ => c + 2 * log (1 - rho b (sin θ ^ 2) * τ)) volume 0 α := by
    refine (hswap.div_const π).congr fun θ hθ => ?_
    rw [Set.uIoc_of_le h.α0.le] at hθ
    rw [hIθ θ (Set.Ioc_subset_Icc_self hθ)]
    field_simp
  have hL := intervalIntegrable_log_sin_sq x 0 α
  have hR := h.intervalIntegrable_log_rho
  have hae : ∀ᵐ θ : ℝ, θ ∈ Set.uIoc 0 α →
      c + 2 * log (1 - rho b (sin θ ^ 2) * τ) - log |x - sin θ ^ 2| - log (rho b (sin θ ^ 2)) =
        log ((al b x + al b (sin θ ^ 2)) / |al b x - al b (sin θ ^ 2)|) := by
    filter_upwards [h.ae_sin_sq_ne x] with θ hθ hm
    have hm' : θ ∈ Set.Icc 0 α := by
      rw [Set.uIoc_of_le h.α0.le] at hm
      exact Set.Ioc_subset_Icc_self hm
    exact (key θ hm' (hθ hm)).symm
  have hi := ((hJ.sub hL).sub hR).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae)
  refine ⟨hi, ?_⟩
  have h1 := h.integral_mden (intervalIntegrable_log_ybal (b := b) x 0 π)
  have h2 : ∫ θ in (0 : ℝ)..α, ∫ φ in (0 : ℝ)..π,
      pois (rho b (sin θ ^ 2)) φ * log |x - ybal b φ| =
      π * ∫ θ in (0 : ℝ)..α, (c + 2 * log (1 - rho b (sin θ ^ 2) * τ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le h.α0.le] at hθ
    exact hIθ θ hθ
  have h3 : ∫ θ in (0 : ℝ)..α, log ((al b x + al b (sin θ ^ 2)) /
      |al b x - al b (sin θ ^ 2)|) =
      (∫ θ in (0 : ℝ)..α, (c + 2 * log (1 - rho b (sin θ ^ 2) * τ))) -
        (∫ θ in (0 : ℝ)..α, log |x - sin θ ^ 2|) -
        ∫ θ in (0 : ℝ)..α, log (rho b (sin θ ^ 2)) := by
    rw [← intervalIntegral.integral_sub hJ hL, ← intervalIntegral.integral_sub (hJ.sub hL) hR]
    exact (intervalIntegral.integral_congr_ae hae).symm
  have e4 : log ((1 - b) / 2 / 2) = c + log τ := by
    have h4 : (1 - b) / 2 / 2 = (1 - b) / 2 / (2 * τ) * τ := by
      field_simp
    rw [hc, ← log_mul (div_pos hr (by positivity)).ne' hτ0.ne', ← h4]
  rw [upot, ustar, h1, h2, hI0, h3, e4]
  field_simp
  simp only [mul_comm τ]
  ring

end Par

/-! ### The substitution `tan θ = k w` -/

lemma al_tan {b w : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    al b (sin (arctan (sqrt (b / (1 - b)) * w)) ^ 2) = sqrt b * sqrt (1 - w ^ 2) := by
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  set k := sqrt (b / (1 - b)) with hk
  have hk2 : k ^ 2 = b / (1 - b) := sq_sqrt (div_pos hb0 h1b).le
  have hw : w ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
  have e : sin (arctan (k * w)) ^ 2 = (k * w) ^ 2 / (1 + (k * w) ^ 2) := by
    rw [sin_arctan, div_pow, sq_sqrt (by positivity)]
  have e2 : (b - sin (arctan (k * w)) ^ 2) / (1 - sin (arctan (k * w)) ^ 2) =
      b * (1 - w ^ 2) := by
    have h3 : 0 < 1 + b / (1 - b) * w ^ 2 := by
      have := mul_nonneg (div_pos hb0 h1b).le (sq_nonneg w)
      linarith
    rw [e, mul_pow, hk2]
    have h4 : 1 - b / (1 - b) * w ^ 2 / (1 + b / (1 - b) * w ^ 2) =
        1 / (1 + b / (1 - b) * w ^ 2) := by
      field_simp
      ring
    rw [h4, div_div_eq_mul_div, div_one, sub_mul, div_mul_cancel₀ _ h3.ne']
    field_simp
    ring
  rw [al, e2, sqrt_mul hb0.le]

/-- The deficit, in the variable `w`. -/
lemma integral_substitution {D α b x y : ℝ} (h : Par D α b)
    (hy : al b x = sqrt b * sqrt (1 - y ^ 2)) {W : ℝ}
    (hW : sqrt (b / (1 - b)) * W = tan α) (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    ∫ θ in (0 : ℝ)..α, log ((al b x + al b (sin θ ^ 2)) / |al b x - al b (sin θ ^ 2)|) =
      ∫ w in (0 : ℝ)..W, sqrt (b / (1 - b)) / (1 + (sqrt (b / (1 - b)) * w) ^ 2) * kern y w := by
  have hb0 := h.b_pos
  have hb1 := h.b_lt_one
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  set k := sqrt (b / (1 - b)) with hk
  have hk0 : 0 < k := sqrt_pos.2 (div_pos hb0 h1b)
  have hα2 : α < π / 2 := by linarith [h.α2, two_le_pi]
  have hα0 := h.α0
  set f : ℝ → ℝ := fun w => arctan (k * w) with hf
  have hder : ∀ w ∈ Set.Ioo 0 W,
      HasDerivWithinAt f (k / (1 + (k * w) ^ 2)) (Set.Ioo 0 W) w := by
    intro w _
    have d := ((hasDerivAt_id w).const_mul k).arctan
    simp only [id_eq, mul_one] at d
    refine (d.congr_deriv ?_).hasDerivWithinAt
    ring
  have hmono : StrictMono f := fun u v huv =>
    arctan_strictMono (mul_lt_mul_of_pos_left huv hk0)
  have himg : f '' Set.Ioo 0 W = Set.Ioo 0 α := by
    have hfW : f W = α := by
      rw [hf]
      simp only
      rw [hW, arctan_tan (by linarith [pi_pos]) hα2]
    have hf0 : f 0 = 0 := by simp [hf]
    ext θ
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← hf0, ← hfW]
      exact ⟨hmono hw.1, hmono hw.2⟩
    · intro hθ
      have hθ2 : θ < π / 2 := hθ.2.trans hα2
      refine ⟨tan θ / k, ?_, ?_⟩
      · have ht : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ2
        refine ⟨div_pos ht hk0, ?_⟩
        rw [div_lt_iff₀ hk0, mul_comm, hW]
        exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hθ.1, pi_pos]) hα2 hθ.2
      · simp only [hf]
        rw [mul_div_cancel₀ _ hk0.ne', arctan_tan (by linarith [hθ.1, pi_pos]) hθ2]
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hmono.injective.injOn
    (fun θ => log ((al b x + al b (sin θ ^ 2)) / |al b x - al b (sin θ ^ 2)|))
  rw [himg] at hcv
  rw [intervalIntegral.integral_of_le h.α0.le, integral_Ioc_eq_integral_Ioo, hcv,
    intervalIntegral.integral_of_le hW0, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
  have h1 : 0 < k / (1 + (k * w) ^ 2) := div_pos hk0 (by positivity)
  have h2 := al_tan hb0 hb1 hw.1.le (hw.2.le.trans hW1)
  rw [← hk] at h2
  have hsb : 0 < sqrt b := sqrt_pos.2 hb0
  rw [abs_of_pos h1, smul_eq_mul]
  congr 1
  simp only [hf]
  rw [h2, hy, kern, ← mul_add, ← mul_sub, abs_mul, abs_of_pos hsb, mul_div_mul_left _ _ hsb.ne']

/-! ### Bounds for the deficit -/

lemma log_rho_bounds {b c : ℝ} (hb : b ≤ 1 / 4) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    -(2 * (sqrt b * c)) - 4 * sqrt b ^ 3 ≤
        log ((1 - sqrt b * c) / (1 + sqrt b * c)) ∧
      log ((1 - sqrt b * c) / (1 + sqrt b * c)) ≤ -(2 * (sqrt b * c)) := by
  set B := sqrt b with hB
  have hB0 : 0 ≤ B := sqrt_nonneg _
  have hB2 : B ≤ 1 / 2 := by
    rw [hB, sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  set u := B * c with hu
  have hu0 : 0 ≤ u := mul_nonneg hB0 hc0
  have huB : u ≤ B := mul_le_of_le_one_right hB0 hc1
  have hu2 : u ≤ 1 / 2 := huB.trans hB2
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 + u := by linarith
  have e : log ((1 - u) / (1 + u)) = -log ((1 + u) / (1 - u)) := by
    rw [← log_inv, inv_div]
  constructor
  · set z := (1 + u) / (1 - u) with hz
    have hz1 : 1 ≤ z := by
      rw [hz, one_le_div h1]
      linarith
    have hz0 : 0 < z := by linarith
    have h3 : log z ≤ sinh (log z) := self_le_sinh_iff.2 (log_nonneg hz1)
    rw [sinh_log hz0] at h3
    have h4 : (z - z⁻¹) / 2 = 2 * u / (1 - u ^ 2) := by
      have h5 : (1 : ℝ) - u ^ 2 = (1 - u) * (1 + u) := by ring
      have := h1.ne'
      have := h2.ne'
      rw [hz, inv_div, h5]
      field_simp
      ring
    have h6 : 2 * u / (1 - u ^ 2) ≤ 2 * u + 4 * B ^ 3 := by
      have h7 : u ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hu0 hu2 2
        linarith
      rw [div_le_iff₀ (by linarith)]
      have h8 := pow_le_pow_left₀ hu0 huB 3
      have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 * B ^ 3 by positivity)
      have h10 := pow_nonneg hB0 3
      nlinarith
    rw [e]
    linarith
  · have h3 := sum_range_le_log_div hu0 (show u < 1 by linarith) 1
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_one, div_one] at h3
    rw [e]
    linarith

/-- `arcsin` is Lipschitz with constant `1 / cos γ` below `sin γ`. -/
lemma arcsin_lower {γ W : ℝ} (hγ : γ ∈ Set.Ioo 0 (π / 2)) (hW0 : 0 ≤ W) (hW : W ≤ sin γ) :
    γ - (sin γ - W) / cos γ ≤ arcsin W := by
  have hpi := pi_pos
  have hq : 0 < cos γ := cos_pos_of_mem_Ioo ⟨by linarith [hγ.1], hγ.2⟩
  have hW1 : W ≤ 1 := hW.trans (sin_le_one _)
  set θ := arcsin W with hθ
  have hθ0 : 0 ≤ θ := arcsin_nonneg.2 hW0
  have hθγ : θ ≤ γ := by
    have := monotone_arcsin hW
    rwa [arcsin_sin (by linarith [hγ.1]) hγ.2.le] at this
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 γ) continuous_sin.continuousOn
    differentiable_sin.differentiableOn (C := cos γ) (fun t ht => by
      rw [interior_Icc] at ht
      rw [Real.deriv_sin]
      exact cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [hγ.2]) ht.2.le)
    θ ⟨hθ0, hθγ⟩ γ ⟨hγ.1.le, le_rfl⟩ hθγ
  rw [hθ, sin_arcsin (by linarith) hW1, ← hθ] at h
  rw [sub_le_comm, le_div_iff₀ hq]
  linarith

/-- The logarithm of `cot (γ / 2)`. -/
lemma phi_zero {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (π / 2)) :
    phi 0 (sin γ) = 2 * sin γ * log (cos (γ / 2) / sin (γ / 2)) := by
  have hpi := pi_pos
  have hs : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2])
  have hq : 0 < cos γ := cos_pos_of_mem_Ioo ⟨by linarith [hγ.1], hγ.2⟩
  have h1 : sqrt (1 - sin γ ^ 2) = cos γ := by
    rw [← cos_sq', sqrt_sq hq.le]
  have hs2 : 0 < sin (γ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hγ.1]) (by linarith [hγ.2])
  have hc2 : 0 < cos (γ / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have e : cos (γ / 2) / sin (γ / 2) = (1 + cos γ) / sin γ := by
    have h2 : γ = 2 * (γ / 2) := by ring
    conv_rhs => rw [h2, cos_two_mul, sin_two_mul]
    field_simp
    ring
  rw [e, log_div (by positivity) hs.ne']
  unfold phi
  rw [h1]
  simp only [zero_pow two_ne_zero, sub_zero, sqrt_one, mul_zero, zero_mul, zero_add, mul_one,
    zero_sub, log_neg_eq_log]
  ring

/-- A uniform lower bound for `phi` in the middle. -/
lemma phi_lower {W p : ℝ} (hW0 : 0 < W) (hWp : W ≤ p) (hp1 : p < 1) :
    W * sqrt (1 - ((3 + p) / 4) ^ 2) / 2 * ((1 - p) / 4) ≤ phi ((1 + p) / 2) W := by
  have hp0 : 0 < p := hW0.trans_le hWp
  have hW1 : W < 1 := hWp.trans_lt hp1
  set y1 := (1 + p) / 2 with hy1
  set y2 := (3 + p) / 4 with hy2
  have h12 : y1 < y2 := by rw [hy1, hy2]; linarith
  have h21 : y2 < 1 := by rw [hy2]; linarith
  have h01 : 0 < y1 := by rw [hy1]; linarith
  have hW2 : W < y1 := by rw [hy1]; linarith
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun y => phi y W) (fun y => -hfun W y) h12
    ((continuousOn_phi_y hW0 hW1).mono (Set.Icc_subset_Icc h01.le h21.le))
    (fun y hy => hasDerivAt_phi_y hW0 hW1 (h01.trans hy.1) (hy.2.trans h21)
      (hW2.trans hy.1).ne')
  have hξ0 : 0 < ξ := h01.trans hξ.1
  have hξ1 : ξ < 1 := hξ.2.trans h21
  have hWξ : W < ξ := hW2.trans hξ.1
  have hbound : W * sqrt (1 - y2 ^ 2) / 2 ≤ hfun W ξ := by
    have hq := sqrt_facts hW0.le hW1
    have hc := sqrt_facts hξ0.le hξ1
    set q := sqrt (1 - W ^ 2) with hqd
    set c := sqrt (1 - ξ ^ 2) with hcd
    set u := ξ * q with hu
    set v := W * c with hv
    have hu0 : 0 < u := mul_pos hξ0 hq.1
    have hv0 : 0 < v := mul_pos hW0 hc.1
    have hu1 : u ≤ 1 := by
      have h1 : q ≤ 1 := by
        rw [hqd, sqrt_le_one]
        nlinarith
      exact (mul_le_of_le_one_right hξ0.le h1).trans hξ1.le
    have hv1 : v ≤ 1 := by
      have h1 : c ≤ 1 := by
        rw [hcd, sqrt_le_one]
        nlinarith
      exact (mul_le_of_le_one_right hW0.le h1).trans hW1.le
    have huv : v < u := by
      have h1 : v ^ 2 < u ^ 2 := by
        rw [hu, hv, mul_pow, mul_pow, hq.2, hc.2]
        have := pow_lt_pow_left₀ hWξ hW0.le two_ne_zero
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hu0.le h1
    have h1 : hfun W ξ = log ((u + v) / (u - v)) := by
      rw [hfun, ← hqd, ← hcd, ← hu, ← hv, abs_of_pos (sub_pos.2 huv)]
    have h2 : v / 2 ≤ log ((u + v) / (u - v)) := by
      have h3 := one_sub_inv_le_log_of_pos (div_pos (add_pos hu0 hv0) (sub_pos.2 huv))
      refine le_trans ?_ h3
      rw [inv_div, one_sub_div (add_pos hu0 hv0).ne', div_le_div_iff₀ two_pos (add_pos hu0 hv0)]
      have h4 : u + v ≤ 2 := by linarith
      have := mul_le_mul_of_nonneg_left h4 hv0.le
      nlinarith
    have h5 : sqrt (1 - y2 ^ 2) ≤ c := by
      refine sqrt_le_sqrt ?_
      have := pow_le_pow_left₀ hξ0.le hξ.2.le 2
      linarith
    rw [h1]
    refine le_trans ?_ h2
    rw [hv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hW0.le) zero_le_two
  have h2 := phi_nonneg hW0 hW1 (h01.trans h12).le h21.le
  have h3 : y2 - y1 = (1 - p) / 4 := by rw [hy1, hy2]; ring
  have h4 : phi y1 W - phi y2 W = hfun W ξ * (y2 - y1) := by
    rw [eq_div_iff (sub_pos.2 h12).ne'] at e
    linear_combination e
  have h5 := mul_le_mul_of_nonneg_right hbound (show 0 ≤ (1 - p) / 4 by linarith)
  rw [← h3] at h5 ⊢
  linarith

/-! ### The potential estimates -/

namespace Par

variable {D α b : ℝ}

/-- The upper limit `W = tan α / k`. -/
lemma W_facts (h : Par D α b) :
    ∃ W : ℝ, sqrt (b / (1 - b)) * W = tan α ∧ 0 < W ∧ W ≤ sin (π / (2 * D)) ∧
      sin (π / (2 * D)) * (1 - b) ≤ W := by
  have hb0 := h.b_pos
  have hb1 := h.b_lt_one
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  have hγ := h.γ_mem
  have hpi := pi_pos
  have hp : 0 < sin (π / (2 * D)) := sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2])
  have hα2 : α < π / 2 := by linarith [h.α2, two_le_pi]
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [h.α0], hα2⟩
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi h.α0 (by linarith)
  set k := sqrt (b / (1 - b)) with hk
  have hk0 : 0 < k := sqrt_pos.2 (div_pos hb0 h1b)
  have htan : 0 < tan α := tan_pos_of_pos_of_lt_pi_div_two h.α0 hα2
  set p := sin (π / (2 * D)) with hpd
  have hkv : k = sqrt b / sqrt (1 - b) := sqrt_div hb0.le _
  set r := sqrt (1 - b) with hr
  have hr0 : 0 < r := sqrt_pos.2 h1b
  have hr1 : r ≤ 1 := by
    rw [hr, sqrt_le_one]
    linarith
  have hrc : r ≤ cos α := by
    rw [hr, sqrt_le_iff]
    refine ⟨hcos.le, ?_⟩
    rw [cos_sq']
    linarith [h.b0]
  have hW : tan α / k = p * r / cos α := by
    have hsb := (sqrt_pos.2 hb0).ne'
    rw [tan_eq_sin_div_cos, hkv, ← h.eq, ← hpd]
    field_simp
  refine ⟨tan α / k, mul_div_cancel₀ _ hk0.ne', div_pos htan hk0, ?_, ?_⟩
  · rw [hW, div_le_iff₀ hcos]
    exact mul_le_mul_of_nonneg_left hrc hp.le
  · rw [hW, le_div_iff₀ hcos]
    refine le_trans (mul_le_of_le_one_right (mul_nonneg hp.le h1b.le) (cos_le_one _)) ?_
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    have h2 := mul_self_sqrt h1b.le
    rw [← hr] at h2
    have := mul_le_mul_of_nonneg_left hr1 hr0.le
    linarith

/-- The data of the deficit at `X²`. -/
lemma deficit (h : Par D α b) {X : ℝ} (hX : X ^ 2 < b) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ y = |X| * sqrt (1 - b) / (sqrt b * sqrt (1 - X ^ 2)) ∧
      al b (X ^ 2) = sqrt b * sqrt (1 - y ^ 2) := by
  have hb0 := h.b_pos
  have hb1 := h.b_lt_one
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  have h1X : 0 < 1 - X ^ 2 := by linarith
  have hsb : 0 < sqrt b := sqrt_pos.2 hb0
  set y := |X| * sqrt (1 - b) / (sqrt b * sqrt (1 - X ^ 2)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = X ^ 2 * (1 - b) / (b * (1 - X ^ 2)) := by
    rw [hy, div_pow, mul_pow, mul_pow, sq_abs, sq_sqrt h1b.le, sq_sqrt hb0.le, sq_sqrt h1X.le]
  have hy1 : y ^ 2 ≤ 1 := by
    rw [hy2, div_le_one (mul_pos hb0 h1X)]
    linarith
  refine ⟨y, hy0, (sq_le_one_iff₀ hy0).1 hy1, rfl, ?_⟩
  have e : (b - X ^ 2) / (1 - X ^ 2) = b * (1 - y ^ 2) := by
    rw [hy2]
    field_simp
    ring
  rw [al, e, sqrt_mul hb0.le]

/-- **Lower bound** for the deficit. -/
lemma deficit_ge (h : Par D α b) {X q₀ : ℝ} (hX : X ^ 2 < b) (hq₀ : 0 < q₀)
    (hq : q₀ ≤ cos (π / (2 * D))) {y W : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hal : al b (X ^ 2) = sqrt b * sqrt (1 - y ^ 2))
    (hW : sqrt (b / (1 - b)) * W = tan α) (hW0 : 0 < W) (hWp : W ≤ sin (π / (2 * D)))
    (hWl : sin (π / (2 * D)) * (1 - b) ≤ W) :
    2 * D / π * sqrt b * sqrt (1 - b) * phi y W - (6 + 4 * D / q₀) * sqrt b ^ 3 ≤
      ustar D α b - upot D α b (X ^ 2) := by
  have hb0 := h.b_pos
  have hb1 := h.b_lt_one
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  have hγ := h.γ_mem
  have hpi := pi_pos
  have hD := h.D1
  set γ := π / (2 * D) with hγd
  set p := sin γ with hpd
  have hp1 : p ≤ 1 := sin_le_one _
  have hp0 : 0 ≤ p := hW0.le.trans hWp
  have hW1 : W < 1 := by
    refine hWp.trans_lt ?_
    rw [hpd, ← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hγ.1]) le_rfl hγ.2
  set B := sqrt b with hB
  have hB0 : 0 < B := sqrt_pos.2 hb0
  have hB2 : B ^ 2 = b := sq_sqrt hb0.le
  set c := sqrt (1 - y ^ 2) with hc
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc1 : c ≤ 1 := by
    rw [hc, sqrt_le_one]
    nlinarith
  set r := sqrt (1 - b) with hr
  have hr0 : 0 < r := sqrt_pos.2 h1b
  have hr2 : r ^ 2 = 1 - b := sq_sqrt h1b.le
  have hr1 : r ≤ 1 := by
    rw [hr, sqrt_le_one]
    linarith
  have hrb : 1 - b ≤ r := by
    have := mul_le_mul_of_nonneg_left hr1 hr0.le
    nlinarith
  set k := sqrt (b / (1 - b)) with hk
  have hk0 : 0 ≤ k := sqrt_nonneg _
  have hk2 : k ^ 2 = b / (1 - b) := sq_sqrt (div_pos hb0 h1b).le
  have hkr : k * (1 - b) = B * r := by
    have e : k = B / r := by rw [hk, hB, hr, sqrt_div hb0.le]
    rw [e, ← hr2]
    field_simp
  have hx0 := sq_nonneg X
  obtain ⟨_, e⟩ := h.ustar_sub_upot hx0 hX
  rw [e, integral_substitution h hal hW hW0.le hW1.le]
  have hik := (integral_kern (y := y) hy0 hy1 hW0 hW1)
  have hlow : k * (1 - b) * (phi y W + 2 * c * arcsin W) ≤
      ∫ w in (0 : ℝ)..W, k / (1 + (k * w) ^ 2) * kern y w := by
    rw [← hik.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hW0.le (hik.1.const_mul _)
      (hik.1.continuousOn_mul (Continuous.continuousOn (Continuous.div continuous_const
        (by fun_prop) fun w => (by positivity : (0 : ℝ) < 1 + (k * w) ^ 2).ne'))) fun w hw => ?_
    refine mul_le_mul_of_nonneg_right ?_ (kern_nonneg _ _)
    have hw1 : w ≤ 1 := hw.2.trans hW1.le
    have h2 : 1 + (k * w) ^ 2 ≤ (1 - b)⁻¹ := by
      have h3 : (k * w) ^ 2 ≤ k ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hw.1 hw1)
      have h4 : (1 - b)⁻¹ = 1 + b / (1 - b) := by
        field_simp
        ring
      rw [h4, ← hk2]
      linarith
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((le_inv_comm₀ h1b (by positivity)).2 h2) hk0
  have hrho : rho b (X ^ 2) = (1 - B * c) / (1 + B * c) := by rw [rho, hal]
  have hlog := (log_rho_bounds h.b4 hc0 hc1).1
  rw [← hB] at hlog
  rw [hrho]
  have harc : γ - p * b / q₀ ≤ arcsin W := by
    refine le_trans ?_ (arcsin_lower hγ hW0.le hWp)
    rw [← hpd]
    refine sub_le_sub_left (div_le_div₀ (mul_nonneg hp0 hb0.le) (by linarith) hq₀ hq) _
  have h2D : 0 ≤ 2 * D / π := by positivity
  have hDγ : 2 * D / π * γ = 1 := by
    rw [hγd]
    field_simp
  have harc2 : 1 - 2 * D / q₀ * b ≤ 2 * D / π * arcsin W := by
    have h3 := mul_le_mul_of_nonneg_left harc h2D
    rw [mul_sub, hDγ] at h3
    refine le_trans (sub_le_sub_left ?_ 1) h3
    have h4 : 2 * D / π * (p * b / q₀) = 2 * D / q₀ * b * (p / π) := by ring
    rw [h4]
    refine mul_le_of_le_one_right (mul_nonneg (div_nonneg (by linarith) hq₀.le) hb0.le) ?_
    rw [div_le_one hpi]
    linarith [two_le_pi]
  have h5 : 2 * (B * c) - (2 + 4 * D / q₀) * B ^ 3 ≤ 2 * D / π * (B * r * (2 * c * arcsin W)) := by
    have e1 : 2 * D / π * (B * r * (2 * c * arcsin W)) =
        2 * (B * c) * (r * (2 * D / π * arcsin W)) := by ring
    rw [e1]
    have h6 : 1 - (1 + 2 * D / q₀) * b ≤ r * (2 * D / π * arcsin W) := by
      have h7 := mul_le_mul_of_nonneg_left harc2 hr0.le
      refine le_trans ?_ h7
      have h8 : 0 ≤ 2 * D / q₀ * b := mul_nonneg (div_nonneg (by linarith) hq₀.le) hb0.le
      have h9 := mul_le_mul_of_nonneg_right hr1 h8
      nlinarith
    have h10 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * (B * c) by positivity)
    refine le_trans ?_ h10
    have h11 : 2 * (B * c) * ((1 + 2 * D / q₀) * b) ≤ (2 + 4 * D / q₀) * B ^ 3 := by
      have e2 : (2 + 4 * D / q₀) * B ^ 3 = 2 * (B * 1) * ((1 + 2 * D / q₀) * b) := by
        rw [← hB2]
        ring
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (add_nonneg zero_le_one (div_nonneg (by linarith) hq₀.le)) hb0.le)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hB0.le) zero_le_two
    have h12 : 2 * (B * c) * (1 - (1 + 2 * D / q₀) * b) =
        2 * (B * c) - 2 * (B * c) * ((1 + 2 * D / q₀) * b) := by ring
    linarith
  have h14 := mul_le_mul_of_nonneg_left hlow h2D
  rw [hkr] at h14
  have e3 : 2 * D / π * (B * r * (phi y W + 2 * c * arcsin W)) =
      2 * D / π * B * r * phi y W + 2 * D / π * (B * r * (2 * c * arcsin W)) := by ring
  have e4 : (6 + 4 * D / q₀) * B ^ 3 = 4 * B ^ 3 + (2 + 4 * D / q₀) * B ^ 3 := by ring
  linarith

/-- **Upper bound** for the deficit at the centre. -/
lemma deficit_zero_le (h : Par D α b) :
    ustar D α b - upot D α b 0 ≤
      4 * D / π * (sin α * (1 + b)) *
        log (cos (π / (4 * D)) / sin (π / (4 * D))) + 2 * sqrt b ^ 3 := by
  have hb0 := h.b_pos
  have hb1 := h.b_lt_one
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  have hγ := h.γ_mem
  have hpi := pi_pos
  have hD := h.D1
  obtain ⟨W, hW, hW0, hWp, _⟩ := h.W_facts
  set γ := π / (2 * D) with hγd
  set p := sin γ with hpd
  have hp0 : 0 < p := hW0.trans_le hWp
  have hp1 : p < 1 := by
    rw [hpd, ← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hγ.1]) le_rfl hγ.2
  have hW1 : W < 1 := hWp.trans_lt hp1
  set B := sqrt b with hB
  have hB0 : 0 < B := sqrt_pos.2 hb0
  have hB2 : B ^ 2 = b := sq_sqrt hb0.le
  set k := sqrt (b / (1 - b)) with hk
  have hk0 : 0 ≤ k := sqrt_nonneg _
  have hkB : k ≤ B * (1 + b) := by
    rw [hk, sqrt_le_iff]
    refine ⟨mul_nonneg hB0.le (by linarith), ?_⟩
    rw [mul_pow, hB2, div_le_iff₀ h1b]
    have h1 : 1 ≤ (1 + b) ^ 2 * (1 - b) := by
      have h2 : 0 ≤ b * (1 - b - b ^ 2) :=
        mul_nonneg hb0.le (by nlinarith [h.b4])
      nlinarith
    have := mul_le_mul_of_nonneg_left h1 hb0.le
    nlinarith
  have hal : al b (0 ^ 2 : ℝ) = B * sqrt (1 - (0 : ℝ) ^ 2) := by
    rw [al, zero_pow two_ne_zero, sub_zero, sub_zero, div_one, sqrt_one, mul_one, hB]
  obtain ⟨_, e⟩ := h.ustar_sub_upot (x := 0) le_rfl hb0
  rw [zero_pow two_ne_zero] at hal
  rw [e, integral_substitution h (y := 0) (by rw [hal, zero_pow two_ne_zero]) hW hW0.le hW1.le]
  have hik := integral_kern (y := 0) le_rfl zero_le_one hW0 hW1
  have hikp := integral_kern (y := 0) le_rfl zero_le_one hp0 hp1
  have hup : ∫ w in (0 : ℝ)..W, k / (1 + (k * w) ^ 2) * kern 0 w ≤ k * (phi 0 p + 2 * γ) := by
    have h1 : ∫ w in (0 : ℝ)..W, k / (1 + (k * w) ^ 2) * kern 0 w ≤
        ∫ w in (0 : ℝ)..W, k * kern 0 w := by
      refine intervalIntegral.integral_mono_on hW0.le
        (hik.1.continuousOn_mul (Continuous.continuousOn (Continuous.div continuous_const
          (by fun_prop) fun w => (by positivity : (0 : ℝ) < 1 + (k * w) ^ 2).ne')))
        (hik.1.const_mul _) fun w _ => ?_
      refine mul_le_mul_of_nonneg_right (div_le_self hk0 ?_) (kern_nonneg _ _)
      have := sq_nonneg (k * w)
      linarith
    have h2 : ∫ w in (0 : ℝ)..W, kern 0 w ≤ ∫ w in (0 : ℝ)..p, kern 0 w :=
      intervalIntegral.integral_mono_interval le_rfl hW0.le hWp
        (Filter.Eventually.of_forall fun w => kern_nonneg _ _) hikp.1
    have h3 : ∫ w in (0 : ℝ)..p, kern 0 w = phi 0 p + 2 * γ := by
      rw [hikp.2, zero_pow two_ne_zero, sub_zero, sqrt_one, mul_one, hpd,
        arcsin_sin (by linarith [hγ.1]) hγ.2.le]
    rw [intervalIntegral.integral_const_mul] at h1
    rw [← h3]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk0)
  have hlog : log (rho b 0) ≤ -(2 * B) := by
    have h1 := (log_rho_bounds h.b4 zero_le_one le_rfl).2
    rw [← hB, mul_one] at h1
    have e2 : rho b 0 = (1 - B) / (1 + B) := by
      rw [rho, hal, sub_zero, sqrt_one, mul_one]
    rwa [e2]
  have h2D : 0 ≤ 2 * D / π := by positivity
  have hDγ : 2 * D / π * γ = 1 := by
    rw [hγd]
    field_simp
  have hL : phi 0 p = 2 * p * log (cos (π / (4 * D)) / sin (π / (4 * D))) := by
    have e3 : γ / 2 = π / (4 * D) := by rw [hγd]; ring
    rw [hpd, phi_zero hγ, e3]
  set L := log (cos (π / (4 * D)) / sin (π / (4 * D))) with hLd
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ phi 0 p := phi_nonneg hp0 hp1 le_rfl zero_le_one
    rw [hL] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hkp : k * p ≤ sin α * (1 + b) := by
    have h1 := mul_le_mul_of_nonneg_right hkB hp0.le
    have h2 : B * p = sin α := h.eq
    have e4 : B * (1 + b) * p = sin α * (1 + b) := by rw [← h2]; ring
    linarith
  have h1 := mul_le_mul_of_nonneg_left hup h2D
  have e5 : 2 * D / π * (k * (phi 0 p + 2 * γ)) =
      4 * D / π * (k * p) * L + 2 * k * (2 * D / π * γ) := by
    rw [hL]
    ring
  rw [hDγ, mul_one] at e5
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkp (show 0 ≤ 4 * D / π by positivity)) hL0
  have e6 : 2 * (B * (1 + b)) = 2 * B + 2 * B ^ 3 := by
    rw [← hB2]
    ring
  linarith

end Par

end ErdosSymmetricRootCounts
