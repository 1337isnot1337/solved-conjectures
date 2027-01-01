import Conjectures.ErdosReddyRational.Oscillator

/-!
# The oscillating factor

`exists_oscillator`: for `ρ ≥ 1/2` there is a real entire `D` of order at most `ρ` with
`D 0 ≠ 0` and `D x - cos (x ^ ρ) → 0` on the ray, as in (20).
-/

open Complex Set MeasureTheory Filter Metric
open scoped Real Topology FourierTransform

namespace ErdosReddyRational

/-- The Laplace transform of `t ↦ E γ (i ^ γ t ^ γ)`. -/
lemma laplace_mittag {γ : ℝ} (hγ : 0 < γ) {s : ℂ} (hs : 2 ≤ s.re) :
    ∫ t in Ioi (0 : ℝ), mittag γ (lam γ * ((t ^ γ : ℝ) : ℂ)) * cexp (-s * t)
      = s ^ ((γ : ℂ) - 1) / (s ^ (γ : ℂ) - lam γ) := by
  have hs0 : s ≠ 0 := fun h => by
    rw [h, zero_re] at hs; linarith
  have hsn : 2 ≤ ‖s‖ := hs.trans (re_le_norm s)
  have hsp : 1 < ‖s ^ (γ : ℂ)‖ := by
    rw [norm_cpow_real]
    exact Real.one_lt_rpow (lt_of_lt_of_le one_lt_two hsn) hγ
  have hsg0 : s ^ (γ : ℂ) ≠ 0 := norm_pos_iff.1 (lt_trans one_pos hsp)
  set term : ℕ → ℝ → ℂ := fun j t =>
    lam γ ^ j / (Real.Gamma (γ * j + 1) : ℂ) * (((t ^ (γ * j) : ℝ) : ℂ) * cexp (-s * t)) with hterm
  have hint : ∀ a : ℝ, 0 ≤ a → ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => t ^ a * Real.exp (-σ * t)) (Ioi 0) := by
    intro a ha σ hσ
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a) (b := σ) (by linarith)
      one_pos hσ
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have hnorm : ∀ j : ℕ, ∀ t ∈ Ioi (0 : ℝ), ‖term j t‖
      = (Real.Gamma (γ * j + 1))⁻¹ * (t ^ (γ * j) * Real.exp (-s.re * t)) := by
    intro j t ht
    simp only [hterm]
    rw [norm_mul, norm_div, norm_pow, norm_lam, one_pow, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Gamma_pos' hγ j).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) < t from ht).le _),
          Complex.norm_exp, one_div]
    simp
  have htint : ∀ j, IntegrableOn (term j) (Ioi 0) := by
    intro j
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (hint (γ * j) (mul_nonneg hγ.le (Nat.cast_nonneg _)) s.re
      (by linarith)) ?_ ?_
    · exact (Measurable.aestronglyMeasurable (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (Real.rpow_nonneg (show (0 : ℝ) < t from ht).le _),
        Complex.norm_exp]
      simp
  have hsum : Summable fun j => ∫ t in Ioi (0 : ℝ), ‖term j t‖ := by
    have hr : ((1 / s.re) ^ γ) < 1 := by
      refine Real.rpow_lt_one (by
        have : 0 < s.re := by linarith
        positivity) ?_ hγ
      rw [div_lt_one (by linarith)]; linarith
    have hr0 : 0 ≤ (1 / s.re) ^ γ := by
      have : 0 < s.re := by linarith
      positivity
    refine ((summable_geometric_of_lt_one hr0 hr).mul_left (1 / s.re)).congr fun j => ?_
    rw [setIntegral_congr_fun measurableSet_Ioi (hnorm j), integral_const_mul]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := γ * j + 1) (r := s.re)
      (by have := mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) j); linarith) (by linarith)
    rw [add_sub_cancel_right] at h
    simp only [neg_mul]
    have hsr : 0 < 1 / s.re := by
      have : 0 < s.re := by linarith
      positivity
    have hG := (Gamma_pos' hγ j).ne'
    rw [h, Real.rpow_add hsr, Real.rpow_one, Real.rpow_mul_natCast hsr.le]
    field_simp
  have hexch := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    htint hsum
  have hval : ∀ j : ℕ, ∫ t in Ioi (0 : ℝ), term j t = s⁻¹ * (lam γ / s ^ (γ : ℂ)) ^ j := by
    intro j
    have ha : 0 ≤ γ * j := mul_nonneg hγ.le (Nat.cast_nonneg _)
    simp only [hterm]
    rw [integral_const_mul, integral_rpow_mul_cexp ha (by linarith)]
    have e : (1 / s) ^ (((γ * j : ℝ) : ℂ) + 1) = s⁻¹ * ((s ^ (γ : ℂ)) ^ j)⁻¹ := by
      have harg : s.arg ≠ π := by
        rw [Ne, arg_eq_pi_iff, not_and_or, not_lt]
        exact Or.inl (by linarith)
      rw [one_div, inv_cpow _ _ harg, cpow_add _ _ hs0, cpow_one, ofReal_mul, ofReal_natCast,
        mul_comm (γ : ℂ), cpow_nat_mul, mul_inv, mul_comm]
    have hG : (Real.Gamma (γ * j + 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Gamma_pos' hγ j).ne'
    rw [e, div_pow]
    field_simp
  have htsum : ∀ t ∈ Ioi (0 : ℝ),
      ∑' j, term j t = mittag γ (lam γ * ((t ^ γ : ℝ) : ℂ)) * cexp (-s * t) := by
    intro t ht
    rw [mittag, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [hterm]
    rw [mul_pow, ← ofReal_pow, Real.rpow_mul_natCast (show (0 : ℝ) < t from ht).le]
    ring
  rw [← setIntegral_congr_fun measurableSet_Ioi htsum, ← hexch.tsum_eq]
  simp_rw [hval]
  have hq : ‖lam γ / s ^ (γ : ℂ)‖ < 1 := by
    rw [norm_div, norm_lam, div_lt_one (lt_trans one_pos hsp)]
    exact hsp
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq, cpow_sub _ _ hs0, cpow_one]
  have h1 : s ^ (γ : ℂ) - lam γ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, norm_lam] at hsp
    exact lt_irrefl _ hsp
  field_simp

/-- `E γ (i ^ γ t ^ γ) = e ^ (i t) / γ + (1 - 1 / γ) e ^ (-t) + o(1)`. -/
lemma tendsto_mittag_sub {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    Tendsto (fun t : ℝ => mittag γ (lam γ * ((t ^ γ : ℝ) : ℂ))
      - ((γ : ℂ)⁻¹ * cexp (I * t) + (1 - (γ : ℂ)⁻¹) * cexp (-t))) atTop (𝓝 0) := by
  set u : ℝ → ℂ := fun t => mittag γ (lam γ * ((t ^ γ : ℝ) : ℂ)) with hu
  set v : ℝ → ℂ := fun t => (γ : ℂ)⁻¹ * cexp (I * t) + (1 - (γ : ℂ)⁻¹) * cexp (-t) with hv
  have huc : Continuous u := (differentiable_mittag hγ).continuous.comp
    (continuous_const.mul (continuous_ofReal.comp (Real.continuous_rpow_const hγ.le)))
  have hvc : Continuous v := by
    rw [hv]; fun_prop
  have hu0 : u 0 = 1 := by
    simp only [hu, Real.zero_rpow hγ.ne', ofReal_zero, mul_zero, mittag]
    rw [tsum_eq_single 0 fun j hj => by rw [zero_pow hj, zero_div]]
    simp [Real.Gamma_one]
  have hv0 : v 0 = 1 := by simp [hv]
  set f : ℝ → ℂ := fun t => (u (max t 0) - v (max t 0)) * cexp (-2 * (max t 0 : ℝ)) with hf
  have hfc : Continuous f := by
    have hm : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
    exact ((huc.comp hm).sub (hvc.comp hm)).mul
      (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp hm)))
  have hf0 : ∀ t ≤ 0, f t = 0 := by
    intro t ht
    simp only [hf, max_eq_right ht, hu0, hv0, sub_self, zero_mul]
  have hfpos : ∀ t ∈ Ioi (0 : ℝ), f t = (u t - v t) * cexp (-2 * t) := by
    intro t ht
    simp only [hf, max_eq_left (show (0 : ℝ) < t from ht).le]
  set B := (1 - (2 / 3 : ℝ) ^ γ)⁻¹ with hB
  have hub : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ Real.exp (3 / 2 * t) * B := by
    intro t ht
    refine (norm_mittag_le hγ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_lam, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht _), Real.rpow_rpow_inv ht hγ.ne']
  have hvb : ∀ t : ℝ, 0 ≤ t → ‖v t‖ ≤ ‖(γ : ℂ)⁻¹‖ + ‖1 - (γ : ℂ)⁻¹‖ := by
    intro t ht
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.2 (by simpa using ht)
  have hexpi : ∀ c : ℝ, 0 < c → IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi 0) :=
    fun c hc => exp_neg_integrableOn_Ioi 0 hc
  have hfi : Integrable f := by
    have hon : IntegrableOn f (Ioi 0) := by
      set M := ‖(γ : ℂ)⁻¹‖ + ‖1 - (γ : ℂ)⁻¹‖ with hM
      refine Integrable.mono' (((hexpi (1 / 2) (by norm_num)).const_mul B).add
        ((hexpi 2 two_pos).const_mul M)) hfc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hfpos t ht, norm_mul, Complex.norm_exp]
      have e : (-2 * (t : ℂ)).re = -2 * t := by simp
      rw [e]
      refine (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add (hub t (show (0 : ℝ) < t from ht).le) (hvb t (show (0 : ℝ) < t from ht).le)))
            (Real.exp_pos _).le).trans
        (le_of_eq ?_)
      have e2 : Real.exp (-(1 / 2) * t) = Real.exp (3 / 2 * t) * Real.exp (-2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [Pi.add_apply]
      rw [e2]; ring
    refine hon.integrable_of_forall_notMem_eq_zero fun t ht => hf0 t ?_
    exact not_lt.1 ht
  have hF : ∀ ξ : ℝ, 𝓕 f ξ = resolvent γ (2 + ((2 * π * ξ : ℝ) : ℂ) * I) := by
    intro ξ
    set s : ℂ := 2 + ((2 * π * ξ : ℝ) : ℂ) * I with hs
    have hsre : s.re = 2 := by simp [hs]
    have h1 : 𝓕 f ξ = ∫ t in Ioi (0 : ℝ), (u t * cexp (-s * t) - v t * cexp (-s * t)) := by
      rw [Real.fourier_real_eq_integral_exp_smul,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun t ht => by
          rw [hf0 t (not_lt.1 ht), smul_zero]]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hfpos t ht, smul_eq_mul]
      have e : cexp (((-2 * π * t * ξ : ℝ) : ℂ) * I) * cexp (-2 * t) = cexp (-s * t) := by
        rw [← Complex.exp_add]
        congr 1
        rw [hs]; push_cast; ring
      rw [← e]; ring
    have hexpc : ∀ a : ℂ, a.re < 0 → IntegrableOn (fun t : ℝ => cexp (a * t)) (Ioi 0) :=
      fun a ha => integrableOn_exp_mul_complex_Ioi ha 0
    have ha1 : (I - s).re < 0 := by simp [hsre]
    have ha2 : (-1 - s).re < 0 := by
      rw [sub_re, neg_re, one_re, hsre]; norm_num
    have hve : ∀ t : ℝ, v t * cexp (-s * t)
        = (γ : ℂ)⁻¹ * cexp ((I - s) * t) + (1 - (γ : ℂ)⁻¹) * cexp ((-1 - s) * t) := by
      intro t
      simp only [hv]
      rw [add_mul, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      ring_nf
    have hvi : IntegrableOn (fun t : ℝ => v t * cexp (-s * t)) (Ioi 0) := by
      simp only [hve]
      exact ((hexpc _ ha1).const_mul _).add ((hexpc _ ha2).const_mul _)
    have hui : IntegrableOn (fun t : ℝ => u t * cexp (-s * t)) (Ioi 0) := by
      refine Integrable.mono' ((hexpi (1 / 2) (by norm_num)).const_mul B) ?_ ?_
      · exact (huc.mul (by fun_prop)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Complex.norm_exp]
        have e : (-s * (t : ℂ)).re = -2 * t := by simp [hsre]
        rw [e]
        refine (mul_le_mul_of_nonneg_right (hub t (show (0 : ℝ) < t from ht).le)
            (Real.exp_pos _).le).trans
          (le_of_eq ?_)
        have e2 : Real.exp (-(1 / 2) * t) = Real.exp (3 / 2 * t) * Real.exp (-2 * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e2]; ring
    rw [h1, integral_sub hui hvi, laplace_mittag hγ hsre.ge]
    simp only [hve]
    rw [integral_add ((hexpc _ ha1).const_mul _) ((hexpc _ ha2).const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_mul_complex_Ioi ha1,
      integral_exp_mul_complex_Ioi ha2]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    have h2 : (-1 : ℂ) / (I - s) = 1 / (s - I) := by
      rw [← neg_sub s I, neg_div_neg_eq]
    have h3 : (-1 : ℂ) / (-1 - s) = 1 / (s + 1) := by
      rw [show (-1 : ℂ) - s = -(s + 1) by ring, neg_div_neg_eq]
    rw [h2, h3, resolvent]
    ring
  obtain ⟨g, hgi, hg0, hgb⟩ := exists_resolvent_bound hγ hγ2
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hgb' : ∀ σ ∈ Icc (0 : ℝ) 2, ∀ᵐ y : ℝ, ‖resolvent γ (σ + y * I)‖ ≤ g y := by
    intro σ hσ
    filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))),
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ)))] with y h0 h1
    exact hgb σ hσ y h0 h1
  have hmeas : ∀ σ : ℝ, Measurable fun y : ℝ => resolvent γ (σ + y * I) := by
    intro σ
    unfold resolvent
    fun_prop
  have hFi : Integrable (𝓕 f) := by
    have e : 𝓕 f = fun ξ => resolvent γ (2 + ((2 * π * ξ : ℝ) : ℂ) * I) := funext hF
    rw [e]
    refine Integrable.mono' (hgi.comp_mul_left' h2π)
      (((hmeas 2).comp (measurable_id.const_mul (2 * π))).aestronglyMeasurable) ?_
    have h := (Measure.quasiMeasurePreserving_smul volume h2π).ae
      (hgb' 2 (right_mem_Icc.2 two_pos.le))
    simpa using h
  set t0 : ℝ → ℝ → ℂ := fun t σ => ∫ y : ℝ, resolvent γ (σ + y * I) * cexp ((σ + y * I) * t)
    with ht0
  have hw : ∀ t : ℝ, 0 < t → u t - v t = ((2 * π : ℝ) : ℂ)⁻¹ * t0 t 2 := by
    intro t ht
    have hinv : 𝓕⁻ (𝓕 f) t = f t := hfi.fourierInv_fourier_eq hFi hfc.continuousAt
    rw [hfpos t ht, Real.fourierInv_eq'] at hinv
    have e : (fun ξ : ℝ => cexp (((2 * π * inner ℝ ξ t : ℝ) : ℂ) * I) • 𝓕 f ξ)
        = fun ξ => (fun y : ℝ => resolvent γ (2 + y * I) * cexp ((y * t : ℝ) * I)) (2 * π * ξ) := by
      funext ξ
      have hin : inner ℝ ξ t = ξ * t := by simp [mul_comm]
      rw [hF, smul_eq_mul, mul_comm, hin]
      congr 2
      push_cast; ring
    rw [e, Measure.integral_comp_mul_left
      (fun y : ℝ => resolvent γ (2 + y * I) * cexp ((y * t : ℝ) * I))] at hinv
    have h1 : t0 t 2 = cexp (2 * t) * ∫ y : ℝ,
        resolvent γ (2 + y * I) * cexp ((y * t : ℝ) * I) := by
      rw [ht0, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have e2 : cexp ((((2 : ℝ) : ℂ) + y * I) * t) = cexp (2 * t) * cexp ((y * t : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [e2]
      push_cast
      ring
    have h2 : cexp (2 * t) * cexp (-2 * t) = 1 := by
      rw [← Complex.exp_add, show (2 : ℂ) * t + -2 * t = 0 by ring, Complex.exp_zero]
    rw [abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * π)), Complex.real_smul,
      ofReal_inv] at hinv
    rw [h1]
    linear_combination (-cexp (2 * t)) * hinv - (u t - v t) * h2
  have hshift : ∀ t : ℝ, 0 < t → ∀ σ ∈ Ioc (0 : ℝ) 2, t0 t σ = t0 t 2 := by
    intro t ht σ hσ
    set G : ℂ → ℂ := fun s => resolvent γ s * cexp (s * t) with hG
    have hGd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ G s := by
      intro s hs
      have hslit : s ∈ slitPlane := Or.inl hs
      have hsI : s ≠ I := fun h => by simp [h] at hs
      have h1 : s ^ (γ : ℂ) - lam γ ≠ 0 := cpow_ne_lam hγ hγ2 hs.le hsI
      have h2 : s - I ≠ 0 := sub_ne_zero.2 hsI
      have h3 : s + 1 ≠ 0 := fun h => by
        have := congrArg re h
        simp at this
        linarith
      have d1 : DifferentiableAt ℂ (fun s : ℂ => s ^ ((γ : ℂ) - 1)) s :=
        differentiableAt_id.cpow_const hslit
      have d2 : DifferentiableAt ℂ (fun s : ℂ => s ^ (γ : ℂ) - lam γ) s :=
        (differentiableAt_id.cpow_const hslit).sub_const _
      have d3 : DifferentiableAt ℂ (resolvent γ) s := by
        unfold resolvent
        exact ((d1.div d2 h1).sub ((differentiableAt_const _).div
          (differentiableAt_id.sub_const _) h2)).sub ((differentiableAt_const _).div
          (differentiableAt_id.add_const _) h3)
      exact d3.mul (differentiableAt_id.mul_const _).cexp
    have hline : ∀ τ ∈ Icc (0 : ℝ) 2, ∀ y : ℝ, y ≠ 0 → y ≠ 1 →
        ‖G (τ + y * I)‖ ≤ g y * Real.exp (2 * t) := by
      intro τ hτ y h0 h1
      simp only [hG]
      rw [norm_mul, Complex.norm_exp]
      have e : (((τ : ℂ) + y * I) * t).re = τ * t := by simp
      rw [e]
      refine mul_le_mul (hgb τ hτ y h0 h1) (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right hτ.2 ht.le)) (Real.exp_pos _).le
        ((norm_nonneg _).trans (hgb τ hτ y h0 h1))
    have hvi : ∀ τ ∈ Icc (0 : ℝ) 2, Integrable fun y : ℝ => G (τ + y * I) := by
      intro τ hτ
      refine Integrable.mono' (hgi.mul_const (Real.exp (2 * t)))
        (((hmeas τ).mul (by fun_prop : Measurable fun y : ℝ =>
          cexp (((τ : ℂ) + y * I) * t))).aestronglyMeasurable) ?_
      filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))),
        (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ)))] with y h0 h1
      exact hline τ hτ y h0 h1
    have hσ2 : σ ∈ Icc (0 : ℝ) 2 := ⟨hσ.1.le, hσ.2⟩
    have h22 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := right_mem_Icc.2 two_pos.le
    have hrect : ∀ M : ℝ, 0 ≤ M →
        (∫ x in σ..2, G (x + ((-M : ℝ) : ℂ) * I)) - (∫ x in σ..2, G (x + (M : ℂ) * I))
          + I * (∫ y in (-M)..M, G (((2 : ℝ) : ℂ) + y * I))
          - I * (∫ y in (-M)..M, G ((σ : ℂ) + y * I)) = 0 := by
      intro M hM
      have h := integral_boundary_rect_eq_zero_of_differentiableOn G
        ((σ : ℂ) + ((-M : ℝ) : ℂ) * I) (((2 : ℝ) : ℂ) + (M : ℂ) * I) (by
          intro s hs
          have hs1 := hs.1
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at hs1
          rw [uIcc_of_le hσ.2] at hs1
          exact (hGd s (lt_of_lt_of_le hσ.1 hs1.1)).differentiableWithinAt)
      simpa [smul_eq_mul] using h
    have htop : ∀ e : ℝ, (e = 1 ∨ e = -1) →
        Tendsto (fun M : ℝ => ∫ x in σ..2, G (x + ((e * M : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
      intro e he
      have hlim : Tendsto (fun M : ℝ => g (e * M) * Real.exp (2 * t) * |2 - σ|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℝ => e * M) atTop (cocompact ℝ) := by
          rw [cocompact_eq_atBot_atTop]
          rcases he with rfl | rfl
          · exact (tendsto_id.mono_right le_sup_right).congr fun M => (one_mul M).symm
          · exact (tendsto_neg_atTop_atBot.mono_right le_sup_left).congr
              fun M => (neg_one_mul M).symm
        simpa using ((hg0.comp h1).mul_const (Real.exp (2 * t))).mul_const |2 - σ|
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop 1] with M hM
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le hσ.2] at hx
      refine hline x ⟨(lt_trans hσ.1 hx.1).le, hx.2⟩ _ ?_ ?_
      · rcases he with rfl | rfl <;> intro h <;> linarith
      · rcases he with rfl | rfl <;> intro h <;> linarith
    have hvert : ∀ τ ∈ Icc (0 : ℝ) 2,
        Tendsto (fun M : ℝ => ∫ y in (-M)..M, G (τ + y * I)) atTop (𝓝 (t0 t τ)) := by
      intro τ hτ
      exact intervalIntegral_tendsto_integral (hvi τ hτ) tendsto_neg_atTop_atBot tendsto_id
    have h1 := ((htop (-1) (Or.inr rfl)).sub (htop 1 (Or.inl rfl))).add
      ((hvert 2 h22).const_mul I)
    have h2 := h1.sub ((hvert σ hσ2).const_mul I)
    have h3 : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 (0 - 0 + I * t0 t 2 - I * t0 t σ)) := by
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with M hM
      simp only [neg_one_mul, one_mul]
      exact hrect M hM
    have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
    rw [sub_zero, zero_add, ← mul_sub, mul_eq_zero, sub_eq_zero] at h4
    exact (h4.resolve_left I_ne_zero).symm
  have hzero : ∀ t : ℝ, 0 < t → t0 t 2 = t0 t 0 := by
    intro t ht
    have hlim : Tendsto (t0 t) (𝓝[>] 0) (𝓝 (t0 t 0)) := by
      have hev : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ∈ Ioc (0 : ℝ) 2 := Ioc_mem_nhdsGT two_pos
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => g y * Real.exp (2 * t)) (Eventually.of_forall fun σ =>
          ((hmeas σ).mul (by fun_prop : Measurable fun y : ℝ =>
            cexp (((σ : ℂ) + y * I) * t))).aestronglyMeasurable) ?_ (hgi.mul_const _) ?_
      · filter_upwards [hev] with σ hσ
        filter_upwards [hgb' σ ⟨hσ.1.le, hσ.2⟩] with y hy
        rw [norm_mul, Complex.norm_exp]
        have e : (((σ : ℂ) + y * I) * t).re = σ * t := by simp
        rw [e]
        exact mul_le_mul hy (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hσ.2 ht.le))
          (Real.exp_pos _).le ((norm_nonneg _).trans hy)
      · filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))),
          (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ)))] with y h0 h1
        have h0' : y ≠ 0 := h0
        have h1' : y ≠ 1 := h1
        set s : ℂ := ((0 : ℝ) : ℂ) + y * I with hs
        have hsre : s.re = 0 := by simp [hs]
        have hsim : s.im = y := by simp [hs]
        have hslit : s ∈ slitPlane := Or.inr (by rw [hsim]; exact h0')
        have hsI : s ≠ I := fun h => h1' (by rw [← hsim, h, I_im])
        have h2 : s ^ (γ : ℂ) - lam γ ≠ 0 := cpow_ne_lam hγ hγ2 hsre.ge hsI
        have h3 : s - I ≠ 0 := sub_ne_zero.2 hsI
        have h4 : s + 1 ≠ 0 := fun h => by
          have := congrArg re h
          simp [hsre] at this
        have hcont : ContinuousAt (fun w : ℂ => resolvent γ w * cexp (w * t)) s := by
          unfold resolvent
          exact ((((continuousAt_cpow_const hslit).div
            ((continuousAt_cpow_const hslit).sub continuousAt_const) h2).sub
            (continuousAt_const.div (continuousAt_id.sub continuousAt_const) h3)).sub
            (continuousAt_const.div (continuousAt_id.add continuousAt_const) h4)).mul
            (continuous_exp.continuousAt.comp (continuousAt_id.mul continuousAt_const))
        have hpath : Tendsto (fun σ : ℝ => (σ : ℂ) + y * I) (𝓝[>] 0) (𝓝 s) := by
          rw [hs]
          exact (((continuous_ofReal.add continuous_const).tendsto (0 : ℝ))).mono_left
            nhdsWithin_le_nhds
        exact hcont.tendsto.comp hpath
    have hconst : Tendsto (t0 t) (𝓝[>] 0) (𝓝 (t0 t 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (two_pos : (0 : ℝ) < 2)] with σ hσ
      exact (hshift t ht σ hσ).symm
    exact tendsto_nhds_unique hconst hlim
  have hRL : Tendsto (fun t : ℝ => t0 t 0) atTop (𝓝 0) := by
    have h := Real.tendsto_integral_exp_smul_cocompact (fun y : ℝ => resolvent γ (y * I))
    have h1 : Tendsto (fun t : ℝ => -t / (2 * π)) atTop (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      exact (tendsto_neg_atTop_atBot.atBot_div_const (by positivity)).mono_right le_sup_left
    refine (h.comp h1).congr fun t => ?_
    simp only [Function.comp, ht0, ofReal_zero, zero_add]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [mul_comm]
    congr 2
    have e : 2 * π * -(y * (-t / (2 * π))) = y * t := by field_simp
    rw [e]; push_cast; ring
  have hfinal : Tendsto (fun t : ℝ => ((2 * π : ℝ) : ℂ)⁻¹ * t0 t 0) atTop (𝓝 0) := by
    simpa using hRL.const_mul (((2 * π : ℝ) : ℂ)⁻¹)
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← hzero t ht, ← hw t ht]

/-- The entire oscillating factor of (20). -/
theorem exists_oscillator {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) : ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ D 0 ≠ 0 ∧
    (∀ x : ℝ, (D x).im = 0) ∧ (∃ C : ℝ, ∀ z, ‖D z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ ρ))) ∧
    Tendsto (fun x : ℝ => (D x).re - Real.cos (x ^ ρ)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ'
  · obtain ⟨D, hD, hDc⟩ := exists_comp_sq (H := Complex.cos) Complex.differentiable_cos
      Complex.cos_neg
    have hsq : ∀ z : ℂ, (z ^ ((2 : ℂ)⁻¹)) ^ 2 = z := fun z => cpow_ofNat_inv_pow z 2
    have hD0 : D 0 ≠ 0 := by
      have h := hDc 0
      rw [zero_pow two_ne_zero, Complex.cos_zero] at h
      rw [h]
      exact one_ne_zero
    refine ⟨D, hD, hD0, fun x => ?_, ⟨1, fun z => ?_⟩, ?_⟩
    · rcases le_total 0 x with hx | hx
      · have e : ((x : ℂ)) = ((√x : ℝ) : ℂ) ^ 2 := by
          rw [← ofReal_pow, Real.sq_sqrt hx]
        rw [e, hDc, ← ofReal_cos, ofReal_im]
      · have e : ((x : ℂ)) = (((√(-x) : ℝ) : ℂ) * I) ^ 2 := by
          rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (neg_nonneg.2 hx), I_sq]
          push_cast; ring
        rw [e, hDc, Complex.cos_mul_I, ← ofReal_cosh, ofReal_im]
    · set w := z ^ ((2 : ℂ)⁻¹) with hw
      have hwn : ‖w‖ = ‖z‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg w), ← norm_pow, hw, hsq]
      rw [← hsq z, ← hw, hDc, norm_pow, ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      refine (norm_cos_le_exp w).trans (Real.exp_le_exp.2 ?_)
      refine (abs_im_le_norm w).trans ?_
      rw [hwn]
      norm_num
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have e : ((x : ℂ)) = ((√x : ℝ) : ℂ) ^ 2 := by
        rw [← ofReal_pow, Real.sq_sqrt hx]
      rw [e, hDc, ← ofReal_cos, ofReal_re, ← Real.sqrt_eq_rpow, sub_self]
  · have hρ0 : 0 < ρ := by linarith
    set γ := ρ⁻¹ with hγdef
    have hγ : 0 < γ := inv_pos.2 hρ0
    have hγ2 : γ < 2 := by
      rw [hγdef, inv_lt_comm₀ hρ0 two_pos]
      linarith
    have hγi : γ⁻¹ = ρ := inv_inv ρ
    set c := starRingEnd ℂ (lam γ) with hc
    have hcn : ‖c‖ = 1 := by rw [hc, Complex.norm_conj, norm_lam]
    set D : ℂ → ℂ := fun z => (γ : ℂ) / 2 * (mittag γ (lam γ * z) + mittag γ (c * z)) with hD
    have hDd : Differentiable ℂ D := by
      have h := differentiable_mittag hγ
      exact (((h.comp (differentiable_id.const_mul _)).add
        (h.comp (differentiable_id.const_mul _))).const_mul _)
    have hDre : ∀ x : ℝ, D x = ((γ * (mittag γ (lam γ * x)).re : ℝ) : ℂ) := by
      intro x
      have h : mittag γ (c * x) = starRingEnd ℂ (mittag γ (lam γ * x)) := by
        rw [conj_mittag, map_mul, conj_ofReal]
      simp only [hD]
      rw [h, add_conj]
      push_cast; ring
    have hD0 : D 0 ≠ 0 := by
      have h : mittag γ 0 = 1 := by
        rw [mittag, tsum_eq_single 0 fun j hj => by rw [zero_pow hj, zero_div]]
        simp [Real.Gamma_one]
      have e : D 0 = (γ : ℂ) := by
        simp only [hD, mul_zero, h]; ring
      rw [e]
      exact ofReal_ne_zero.2 hγ.ne'
    refine ⟨D, hDd, hD0, fun x => by rw [hDre, ofReal_im], ?_, ?_⟩
    · set B := (1 - (2 / 3 : ℝ) ^ γ)⁻¹ with hB
      have hB0 : 0 < B := inv_pos.2 (sub_pos.2 (two_thirds_rpow_lt_one hγ))
      refine ⟨3 / 2 + |Real.log (γ * B)|, fun z => ?_⟩
      set r := ‖z‖ ^ ρ with hr
      have hr0 : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
      have hm : ∀ a : ℂ, ‖a‖ = 1 → ‖mittag γ (a * z)‖ ≤ Real.exp (3 / 2 * r) * B := by
        intro a ha
        have h := norm_mittag_le hγ (a * z)
        rwa [norm_mul, ha, one_mul, hγi] at h
      have h1 : ‖D z‖ ≤ γ * B * Real.exp (3 / 2 * r) := by
        have h2 : ‖(γ : ℂ) / 2‖ = γ / 2 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hγ.le, Complex.norm_ofNat]
        simp only [hD]
        rw [norm_mul, h2]
        refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (hm _ (norm_lam γ)) (hm _ hcn))) (by positivity)).trans (le_of_eq (by ring))
      refine h1.trans ?_
      have h3 : γ * B ≤ Real.exp |Real.log (γ * B)| := by
        conv_lhs => rw [← Real.exp_log (mul_pos hγ hB0)]
        exact Real.exp_le_exp.2 (le_abs_self _)
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [abs_nonneg (Real.log (γ * B)), mul_nonneg (abs_nonneg (Real.log (γ * B))) hr0]
    · have h := (tendsto_mittag_sub hγ hγ2).comp (tendsto_rpow_atTop hρ0)
      have h1 : Tendsto (fun x : ℝ => γ * (mittag γ (lam γ * (((x ^ ρ) ^ γ : ℝ) : ℂ))
          - ((γ : ℂ)⁻¹ * cexp (I * (x ^ ρ : ℝ))
            + (1 - (γ : ℂ)⁻¹) * cexp (-(x ^ ρ : ℝ)))).re
          + (γ - 1) * Real.exp (-(x ^ ρ))) atTop (𝓝 0) := by
        have h2 := ((continuous_re.tendsto 0).comp h).const_mul γ
        have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_rpow_atTop hρ0))).const_mul (γ - 1)
        simpa [Function.comp_def] using h2.add h3
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have e1 : (x ^ ρ) ^ γ = x := Real.rpow_rpow_inv hx hρ0.ne'
      have e2 : (cexp (I * (x ^ ρ : ℝ))).re = Real.cos (x ^ ρ) := by
        rw [mul_comm, exp_ofReal_mul_I_re]
      have e3 : cexp (-((x ^ ρ : ℝ) : ℂ)) = ((Real.exp (-(x ^ ρ)) : ℝ) : ℂ) := by
        rw [ofReal_exp, ofReal_neg]
      have e4 : (γ : ℂ)⁻¹ = ((γ⁻¹ : ℝ) : ℂ) := (ofReal_inv γ).symm
      rw [hDre, ofReal_re, e1, e3, e4,
        show (1 : ℂ) - ((γ⁻¹ : ℝ) : ℂ) = ((1 - γ⁻¹ : ℝ) : ℂ) by push_cast; ring,
        sub_re, add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re, e2]
      have h4 : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ.ne'
      linear_combination (Real.exp (-(x ^ ρ)) - Real.cos (x ^ ρ)) * h4

end ErdosReddyRational
