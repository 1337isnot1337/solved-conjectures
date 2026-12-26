import Conjectures.ErdosSymmetricRootCounts.Potential
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Balayage onto `[b,1]`

With `y φ = (1+b)/2 + (1-b)/2 · cos φ`, the Poisson integrals of `log |x - y φ|`.
-/

namespace ErdosSymmetricRootCounts

open Real MeasureTheory Filter
open scoped Topology Interval

/-- The point of `[b,1]` with angle `φ`. -/
noncomputable def ybal (b φ : ℝ) : ℝ := (1 + b) / 2 + (1 - b) / 2 * cos φ

/-- `sqrt ((b-s)/(1-s))`. -/
noncomputable def al (b s : ℝ) : ℝ := sqrt ((b - s) / (1 - s))

/-- The Poisson parameter of the point `s < b`. -/
noncomputable def rho (b s : ℝ) : ℝ := (1 - al b s) / (1 + al b s)

lemma al_facts {b s : ℝ} (hb : b < 1) (hs0 : 0 ≤ s) (hs : s < b) :
    0 < al b s ∧ al b s ^ 2 = (b - s) / (1 - s) ∧ al b s ^ 2 ≤ b := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < (b - s) / (1 - s) := div_pos (by linarith) h1
  have h3 : al b s ^ 2 = (b - s) / (1 - s) := sq_sqrt h2.le
  refine ⟨sqrt_pos.2 h2, h3, ?_⟩
  rw [h3, div_le_iff₀ h1]
  have := mul_nonneg hs0 (sub_nonneg.2 hb.le)
  linarith

lemma rho_facts {b s : ℝ} (hb : b < 1) (hs0 : 0 ≤ s) (hs : s < b) :
    0 < rho b s ∧ rho b s < 1 ∧ rho b s ≤ 1 - al b s := by
  obtain ⟨h1, h2, h3⟩ := al_facts hb hs0 hs
  have h4 : al b s < 1 := by
    by_contra h
    have := one_le_pow₀ (not_lt.1 h) (n := 2)
    linarith
  unfold rho
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_lt_one (by linarith)]
    linarith
  · exact div_le_self (by linarith) (by linarith)

lemma abs_rho_lt {b s : ℝ} (hb : b < 1) (hs0 : 0 ≤ s) (hs : s < b) : |rho b s| < 1 := by
  obtain ⟨h1, h2, _⟩ := rho_facts hb hs0 hs
  rwa [abs_of_pos h1]

/-- `s` recovered from its Poisson parameter. -/
lemma rho_spec {b s : ℝ} (hb : b < 1) (hs0 : 0 ≤ s) (hs : s < b) :
    s = (1 + b) / 2 - (1 - b) / 2 * ((rho b s + (rho b s)⁻¹) / 2) ∧
      sqrt ((b - s) * (1 - s)) = (1 - b) / 2 * (((rho b s)⁻¹ - rho b s) / 2) := by
  obtain ⟨h1, h2, _⟩ := al_facts hb hs0 hs
  have h4 := (rho_facts hb hs0 hs).1
  have h5 : al b s < 1 := by
    have := (rho_facts hb hs0 hs).2.2
    linarith
  have hs1 : 0 < 1 - s := by linarith
  have h7 : 1 - al b s ≠ 0 := by linarith
  have h8 : 1 + al b s ≠ 0 := by linarith
  have h9 : sqrt ((b - s) * (1 - s)) = al b s * (1 - s) := by
    have e : (b - s) * (1 - s) = (al b s * (1 - s)) ^ 2 := by
      rw [mul_pow, h2]
      field_simp
    rw [e, sqrt_sq (mul_pos h1 hs1).le]
  have hinv : (rho b s)⁻¹ = (1 + al b s) / (1 - al b s) := by rw [rho, inv_div]
  have key : al b s ^ 2 * (1 - s) = b - s := by
    rw [h2, div_mul_cancel₀ _ hs1.ne']
  have h12 : 1 - al b s ^ 2 ≠ 0 := by
    have e : 1 - al b s ^ 2 = (1 - al b s) * (1 + al b s) := by ring
    rw [e]
    exact mul_ne_zero h7 h8
  have e5 : (rho b s + (rho b s)⁻¹) / 2 = (1 + al b s ^ 2) / (1 - al b s ^ 2) := by
    rw [hinv, rho]
    field_simp
    ring
  have e6 : ((rho b s)⁻¹ - rho b s) / 2 = 2 * al b s / (1 - al b s ^ 2) := by
    rw [hinv, rho]
    field_simp
    ring
  rw [e5, e6, h9]
  constructor
  · field_simp
    linear_combination (2 : ℝ) * key
  · field_simp
    linear_combination (-1 : ℝ) * key

lemma ybal_sub {b s : ℝ} (hb : b < 1) (hs0 : 0 ≤ s) (hs : s < b) (φ : ℝ) :
    ybal b φ - s = (1 - b) / 2 * (1 + 2 * rho b s * cos φ + rho b s ^ 2) / (2 * rho b s) := by
  have h := (rho_spec hb hs0 hs).1
  have h0 := (rho_facts hb hs0 hs).1.ne'
  set ρ := rho b s
  rw [ybal]
  conv_lhs => rw [h]
  field_simp
  ring

/-- The Poisson kernel is the density of the harmonic measure of `s`. -/
lemma sqrt_div_ybal_sub {b s : ℝ} (hb : b < 1) (hs0 : 0 ≤ s) (hs : s < b) (φ : ℝ) :
    sqrt ((b - s) * (1 - s)) / (ybal b φ - s) = pois (rho b s) φ := by
  have h0 := (rho_facts hb hs0 hs).1
  have hd := pois_den_pos (abs_rho_lt hb hs0 hs) φ
  have hr : (0 : ℝ) < (1 - b) / 2 := by linarith
  rw [ybal_sub hb hs0 hs, (rho_spec hb hs0 hs).2, pois]
  set ρ := rho b s
  have := h0.ne'
  have := hr.ne'
  have := hd.ne'
  field_simp

lemma log_norm_one_add_mul (τ φ : ℝ) (h : 0 < 1 + 2 * τ * cos φ + τ ^ 2) :
    log ‖1 + (τ : ℂ) * circleMap 0 1 φ‖ + log ‖1 + (τ : ℂ) * circleMap 0 1 (-φ)‖ =
      log (1 + 2 * τ * cos φ + τ ^ 2) := by
  have e : ∀ θ : ℝ, ‖1 + (τ : ℂ) * circleMap 0 1 θ‖ = sqrt (1 + 2 * τ * cos θ + τ ^ 2) := by
    intro θ
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
      Complex.mul_im, add_zero, zero_add]
    linear_combination τ ^ 2 * sin_sq_add_cos_sq θ
  rw [e, e, cos_neg, log_sqrt h.le]
  ring

/-- The balayage of a point `x < b`, seen from `s < b` (or from infinity when `ρ = 0`). -/
lemma integral_pois_log_lt {b x ρ : ℝ} (hb : b < 1) (hx0 : 0 ≤ x) (hx : x < b) (hρ : |ρ| < 1) :
    ∫ φ in (0 : ℝ)..π, pois ρ φ * log (ybal b φ - x) =
      π * (log ((1 - b) / 2 / (2 * rho b x)) + 2 * log (1 - ρ * rho b x)) := by
  set τ := rho b x with hτ
  have hτ0 := (rho_facts hb hx0 hx).1
  have hτ1 := abs_rho_lt hb hx0 hx
  rw [← hτ] at hτ0 hτ1
  have hr : (0 : ℝ) < (1 - b) / 2 := by linarith
  have hnorm : ‖(τ : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have h := integral_pois_log hρ hnorm
  have hpos : 0 < 1 - τ * ρ := by
    have h1 : |τ * ρ| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hρ.le).trans_lt hτ1
    linarith [le_abs_self (τ * ρ)]
  have e1 : ‖1 - (τ : ℂ) * ρ‖ = 1 - τ * ρ := by
    rw [show 1 - (τ : ℂ) * ρ = ((1 - τ * ρ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  rw [e1, mul_comm τ ρ] at h
  have e2 : ∀ φ, pois ρ φ * log (ybal b φ - x) =
      log ((1 - b) / 2 / (2 * τ)) * pois ρ φ + pois ρ φ *
        (log ‖1 + (τ : ℂ) * circleMap 0 1 φ‖ + log ‖1 + (τ : ℂ) * circleMap 0 1 (-φ)‖) := by
    intro φ
    have hd := pois_den_pos hτ1 φ
    rw [log_norm_one_add_mul τ φ hd, ybal_sub hb hx0 hx, ← hτ]
    have e3 : (1 - b) / 2 * (1 + 2 * τ * cos φ + τ ^ 2) / (2 * τ) =
        (1 - b) / 2 / (2 * τ) * (1 + 2 * τ * cos φ + τ ^ 2) := by ring
    rw [e3, log_mul (div_pos hr (by positivity)).ne' hd.ne']
    ring
  have hi1 : IntervalIntegrable (fun φ => log ((1 - b) / 2 / (2 * τ)) * pois ρ φ) volume 0 π :=
    ((continuous_pois hρ).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ => pois ρ φ *
      (log ‖1 + (τ : ℂ) * circleMap 0 1 φ‖ + log ‖1 + (τ : ℂ) * circleMap 0 1 (-φ)‖))
      volume 0 π := by
    refine Continuous.intervalIntegrable ((continuous_pois hρ).mul ?_) _ _
    have : (fun φ => log ‖1 + (τ : ℂ) * circleMap 0 1 φ‖ +
        log ‖1 + (τ : ℂ) * circleMap 0 1 (-φ)‖) = fun φ => log (1 + 2 * τ * cos φ + τ ^ 2) :=
      funext fun φ => log_norm_one_add_mul τ φ (pois_den_pos hτ1 φ)
    rw [this]
    exact Continuous.log (by fun_prop) fun φ => (pois_den_pos hτ1 φ).ne'
  rw [intervalIntegral.integral_congr fun φ _ => e2 φ, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, integral_pois hρ, h]
  ring

lemma analytic_one_sub_exp (ψ c : ℝ) :
    AnalyticOnNhd ℝ (fun φ : ℝ => 1 - Complex.exp (((ψ + c * φ : ℝ) : ℂ) * Complex.I))
      Set.univ := by
  intro φ _
  have h1 : AnalyticAt ℝ (fun φ : ℝ => ((ψ + c * φ : ℝ) : ℂ)) φ :=
    Complex.ofRealCLM.analyticAt _ |>.comp (analyticAt_const.add
      (analyticAt_const.mul analyticAt_id))
  exact analyticAt_const.sub (AnalyticAt.comp (g := Complex.exp) (analyticAt_cexp.restrictScalars (𝕜 := ℝ))
    (h1.mul analyticAt_const))

lemma intervalIntegrable_log_one_sub_exp (ψ c a b : ℝ) :
    IntervalIntegrable (fun φ : ℝ => log ‖1 - Complex.exp (((ψ + c * φ : ℝ) : ℂ) * Complex.I)‖)
      volume a b :=
  MeromorphicOn.intervalIntegrable_log_norm
    ((analytic_one_sub_exp ψ c).mono (Set.subset_univ _)).meromorphicOn

lemma norm_one_sub_exp (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ = sqrt (2 - 2 * cos θ) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
    Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
  linear_combination sin_sq_add_cos_sq θ

lemma abs_log_norm_one_sub_mul_le {t θ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≠ 0) :
    |log ‖1 - (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖| ≤
      |log ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖| + log 2 := by
  set e := Complex.exp ((θ : ℂ) * Complex.I) with he
  have hne : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h0 : 0 < ‖1 - e‖ := lt_of_le_of_ne (norm_nonneg _) h.symm
  have h1 : 1 - t ≤ ‖1 - (t : ℂ) * e‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * e)
    rwa [norm_one, norm_mul, hne, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0] at this
  have h2 : ‖1 - e‖ ≤ 2 * ‖1 - (t : ℂ) * e‖ := by
    have e1 : 1 - e = (1 - (t : ℂ) * e) - ((1 - t : ℝ) : ℂ) * e := by push_cast; ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h3 : ‖1 - (t : ℂ) * e‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, hne, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
    linarith
  have h4 : 0 < ‖1 - (t : ℂ) * e‖ := by linarith
  have h5 := log_le_log h4 h3
  have h6 := log_le_log h0 h2
  rw [log_mul two_ne_zero h4.ne'] at h6
  have h7 := log_nonneg (one_le_two (α := ℝ))
  have h8 := neg_abs_le (log ‖1 - e‖)
  have h9 := abs_nonneg (log ‖1 - e‖)
  rw [abs_le]
  constructor <;> linarith

/-- The balayage of a point `x ∈ [b,1]`. -/
lemma integral_pois_log_ge {b x ρ : ℝ} (hb : b < 1) (hx : b ≤ x) (hx1 : x ≤ 1) (hρ : |ρ| < 1) :
    IntervalIntegrable (fun φ => pois ρ φ * log |x - ybal b φ|) volume 0 π ∧
      ∫ φ in (0 : ℝ)..π, pois ρ φ * log |x - ybal b φ| =
        π * log ((1 - b) / 2 / 2 * (1 + 2 * ρ * ((x - (1 + b) / 2) / ((1 - b) / 2)) + ρ ^ 2)) := by
  have hpi := pi_pos
  have hr : (0 : ℝ) < (1 - b) / 2 := by linarith
  set κ := (x - (1 + b) / 2) / ((1 - b) / 2) with hκ
  have hκ1 : -1 ≤ κ := by
    rw [hκ, le_div_iff₀ hr]
    linarith
  have hκ2 : κ ≤ 1 := by
    rw [hκ, div_le_one hr]
    linarith
  set ψ := arccos κ with hψ
  have hcψ : cos ψ = κ := cos_arccos hκ1 hκ2
  set E : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I) with hE
  set G : ℝ → ℝ → ℝ := fun t φ => log ‖1 - (t : ℂ) * E (ψ + 1 * φ)‖ +
    log ‖1 - (t : ℂ) * E (ψ + (-1) * φ)‖ with hG
  -- the value at `t = 1`
  have hbad : ∀ᵐ φ : ℝ, ‖1 - E (ψ + 1 * φ)‖ ≠ 0 ∧ ‖1 - E (ψ + (-1) * φ)‖ ≠ 0 := by
    have hc : Set.Countable ({φ : ℝ | cos (ψ + φ) = 1} ∪ {φ : ℝ | cos (ψ - φ) = 1}) := by
      refine Set.Countable.union ?_ ?_
      · refine (Set.countable_range fun k : ℤ => k * (2 * π) - ψ).mono fun φ hφ => ?_
        obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 hφ
        exact ⟨k, by simp only; linarith⟩
      · refine (Set.countable_range fun k : ℤ => ψ - k * (2 * π)).mono fun φ hφ => ?_
        obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 hφ
        exact ⟨k, by simp only; linarith⟩
    filter_upwards [hc.ae_notMem volume] with φ hφ
    rw [Set.mem_union, not_or] at hφ
    have aux : ∀ θ : ℝ, cos θ ≠ 1 → ‖1 - E θ‖ ≠ 0 := by
      intro θ hθ
      rw [hE, norm_one_sub_exp]
      have : cos θ < 1 := lt_of_le_of_ne (cos_le_one _) hθ
      exact (sqrt_pos.2 (by linarith)).ne'
    refine ⟨aux _ ?_, aux _ ?_⟩
    · rw [one_mul]
      exact hφ.1
    · rw [neg_one_mul, ← sub_eq_add_neg]
      exact hφ.2
  have hlimit : ∀ᵐ φ : ℝ, log ((1 - b) / 2 / 2) + G 1 φ = log |x - ybal b φ| := by
    filter_upwards [hbad] with φ hφ
    have hsq : ∀ θ : ℝ, ‖1 - E θ‖ ≠ 0 → 0 < 2 - 2 * cos θ ∧
        log ‖1 - E θ‖ = log (2 - 2 * cos θ) / 2 := by
      intro θ hθ
      rw [hE, norm_one_sub_exp] at hθ ⊢
      have : 0 < 2 - 2 * cos θ := by
        by_contra h
        exact hθ (sqrt_eq_zero'.2 (not_lt.1 h))
      exact ⟨this, log_sqrt this.le⟩
    obtain ⟨p1, l1⟩ := hsq _ hφ.1
    obtain ⟨p2, l2⟩ := hsq _ hφ.2
    have hprod : (2 - 2 * cos (ψ + 1 * φ)) * (2 - 2 * cos (ψ + (-1) * φ)) =
        (2 * (κ - cos φ)) ^ 2 := by
      rw [one_mul, neg_one_mul, ← sub_eq_add_neg, cos_add, cos_sub, ← hcψ]
      linear_combination (4 * cos φ ^ 2 - 4) * sin_sq_add_cos_sq ψ -
        4 * sin ψ ^ 2 * sin_sq_add_cos_sq φ
    have hne : κ - cos φ ≠ 0 := by
      intro h
      rw [h] at hprod
      simp only [mul_zero, zero_pow two_ne_zero] at hprod
      exact (mul_pos p1 p2).ne' hprod
    have hlog := congrArg log hprod
    rw [log_mul p1.ne' p2.ne', log_pow, log_mul two_ne_zero hne] at hlog
    have habs : |x - ybal b φ| = (1 - b) / 2 * |κ - cos φ| := by
      have e : x - ybal b φ = (1 - b) / 2 * (κ - cos φ) := by
        have h1 : (1 - b) / 2 * κ = x - (1 + b) / 2 := by
          rw [hκ, mul_div_cancel₀ _ hr.ne']
        rw [ybal, mul_sub, h1]
        ring
      rw [e, abs_mul, abs_of_pos hr]
    have e4 : log ((1 - b) / 2 / 2) = log ((1 - b) / 2) - log 2 := log_div hr.ne' two_ne_zero
    rw [habs, log_mul hr.ne' (abs_ne_zero.2 hne), log_abs, hG]
    simp only [Complex.ofReal_one, one_mul (E _)]
    rw [l1, l2, e4]
    push_cast at hlog
    linarith
  set dom : ℝ → ℝ := fun φ => (|log ‖1 - E (ψ + 1 * φ)‖| + log 2) +
    (|log ‖1 - E (ψ + (-1) * φ)‖| + log 2) with hdom
  have hdomi : IntervalIntegrable dom volume 0 π :=
    ((intervalIntegrable_log_one_sub_exp ψ 1 0 π).abs.add intervalIntegrable_const).add
      ((intervalIntegrable_log_one_sub_exp ψ (-1) 0 π).abs.add intervalIntegrable_const)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ φ : ℝ, |pois ρ φ * G t φ| ≤
      (1 - ρ ^ 2) / (1 - |ρ|) ^ 2 * dom φ := by
    intro t ht
    filter_upwards [hbad] with φ hφ
    have h1 := abs_log_norm_one_sub_mul_le ht.1 ht.2 hφ.1
    have h2 := abs_log_norm_one_sub_mul_le ht.1 ht.2 hφ.2
    have h3 : |G t φ| ≤ dom φ := (abs_add_le _ _).trans (add_le_add h1 h2)
    have h4 : pois ρ φ ≤ (1 - ρ ^ 2) / (1 - |ρ|) ^ 2 := by
      have h5 : 0 ≤ 1 - ρ ^ 2 := by
        have := (sq_lt_one_iff_abs_lt_one ρ).2 hρ
        linarith
      have h6 : 0 < (1 - |ρ|) ^ 2 := pow_pos (by linarith) 2
      refine div_le_div_of_nonneg_left h5 h6 ?_
      have h7 : -|ρ| ≤ ρ * cos φ := by
        have : |ρ * cos φ| ≤ |ρ| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
        linarith [neg_abs_le (ρ * cos φ)]
      rw [sub_sq, sq_abs]
      linarith
    rw [abs_mul, abs_of_nonneg (pois_nonneg hρ φ)]
    exact mul_le_mul h4 h3 (abs_nonneg _) ((pois_nonneg hρ φ).trans h4)
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun φ => pois ρ φ * G t φ)
      (volume.restrict (Ι 0 π)) := by
    intro t
    have h1 : Measurable fun φ => pois ρ φ * G t φ := by
      refine (continuous_pois hρ).measurable.mul (Measurable.add ?_ ?_) <;>
        refine Real.measurable_log.comp (Continuous.measurable ?_) <;>
        simp only [hE] <;> fun_prop
    exact h1.aestronglyMeasurable
  have hlim : Tendsto (fun t => ∫ φ in (0 : ℝ)..π, pois ρ φ * G t φ) (𝓝[<] 1)
      (𝓝 (∫ φ in (0 : ℝ)..π, pois ρ φ * G 1 φ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun φ => (1 - ρ ^ 2) / (1 - |ρ|) ^ 2 * dom φ) (Eventually.of_forall hmeas) ?_
      (hdomi.const_mul _) ?_
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      filter_upwards [hbound t ⟨ht.1.le, ht.2.le⟩] with φ hφ _
      exact hφ
    · filter_upwards [hbad] with φ hφ _
      refine tendsto_nhdsWithin_of_tendsto_nhds (Tendsto.const_mul _ (Tendsto.add ?_ ?_))
      all_goals
        refine Tendsto.log (Tendsto.norm (tendsto_const_nhds.sub
          (Tendsto.mul_const _ (Complex.continuous_ofReal.tendsto _)))) ?_
        simp only [Complex.ofReal_one, one_mul (E _)]
      exacts [hφ.1, hφ.2]
  have hval : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∫ φ in (0 : ℝ)..π, pois ρ φ * G t φ =
      2 * π * log ‖1 + (t : ℂ) * E ψ * ρ‖ := by
    intro t ht
    have hn : ‖-((t : ℂ) * E ψ)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, hE, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg ht.1.le]
      exact ht.2
    have h := integral_pois_log hρ hn
    rw [show 1 - -((t : ℂ) * E ψ) * ρ = 1 + (t : ℂ) * E ψ * ρ by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have e : ∀ c : ℝ, 1 + -((t : ℂ) * E ψ) * circleMap 0 1 (c * φ) =
        1 - (t : ℂ) * E (ψ + c * φ) := by
      intro c
      have : E (ψ + c * φ) = E ψ * circleMap 0 1 (c * φ) := by
        simp only [hE, circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    have e1 := e 1
    have e2 := e (-1)
    rw [one_mul] at e1
    rw [neg_one_mul] at e2
    simp only [hG]
    rw [e1, e2, one_mul, neg_one_mul]
  have hlim2 : Tendsto (fun t => ∫ φ in (0 : ℝ)..π, pois ρ φ * G t φ) (𝓝[<] 1)
      (𝓝 (2 * π * log ‖1 + ((1 : ℝ) : ℂ) * E ψ * ρ‖)) := by
    have hne : ‖1 + ((1 : ℝ) : ℂ) * E ψ * ρ‖ ≠ 0 := by
      rw [norm_ne_zero_iff, Complex.ofReal_one, one_mul]
      intro h
      have h1 : E ψ * ρ = -1 := by linear_combination h
      have h2 := congrArg norm h1
      rw [norm_mul, hE, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, norm_one,
        Complex.norm_real, Real.norm_eq_abs] at h2
      exact hρ.ne h2
    have hc : Tendsto (fun t : ℝ => 2 * π * log ‖1 + (t : ℂ) * E ψ * ρ‖) (𝓝[<] 1)
        (𝓝 (2 * π * log ‖1 + ((1 : ℝ) : ℂ) * E ψ * ρ‖)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (Tendsto.const_mul _ (Tendsto.log
        (Tendsto.norm (tendsto_const_nhds.add (Tendsto.mul_const _ (Tendsto.mul_const _
          (Complex.continuous_ofReal.tendsto _))))) hne))
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    exact (hval t ht).symm
  have h1 := tendsto_nhds_unique hlim hlim2
  have hnorm : 2 * log ‖1 + ((1 : ℝ) : ℂ) * E ψ * ρ‖ = log (1 + 2 * ρ * κ + ρ ^ 2) := by
    have e : ‖1 + ((1 : ℝ) : ℂ) * E ψ * ρ‖ = sqrt (1 + 2 * ρ * κ + ρ ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, ← hcψ]
      congr 1
      simp only [hE, Complex.ofReal_one, one_mul, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
        zero_add]
      linear_combination ρ ^ 2 * sin_sq_add_cos_sq ψ
    have hd : 0 ≤ 1 + 2 * ρ * κ + ρ ^ 2 := by
      have := (pois_den_pos hρ ψ).le
      rwa [hcψ] at this
    rw [e, log_sqrt hd]
    ring
  have hd : 0 < 1 + 2 * ρ * κ + ρ ^ 2 := by
    have := pois_den_pos hρ ψ
    rwa [hcψ] at this
  have hG1 : IntervalIntegrable (fun φ => pois ρ φ * G 1 φ) volume 0 π := by
    refine (hdomi.const_mul ((1 - ρ ^ 2) / (1 - |ρ|) ^ 2)).mono_fun' (hmeas 1) ?_
    exact ae_restrict_of_ae (hbound 1 ⟨zero_le_one, le_rfl⟩)
  have hi1 : IntervalIntegrable (fun φ => log ((1 - b) / 2 / 2) * pois ρ φ) volume 0 π :=
    ((continuous_pois hρ).const_mul _).intervalIntegrable _ _
  have hsum := hi1.add hG1
  have hae : ∀ᵐ φ : ℝ, φ ∈ Ι 0 π → log ((1 - b) / 2 / 2) * pois ρ φ + pois ρ φ * G 1 φ =
      pois ρ φ * log |x - ybal b φ| := by
    filter_upwards [hlimit] with φ hφ _
    rw [← hφ]
    ring
  refine ⟨hsum.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add hi1 hG1,
    intervalIntegral.integral_const_mul, integral_pois hρ, h1,
    log_mul (div_pos hr two_pos).ne' hd.ne', ← hnorm]
  ring

end ErdosSymmetricRootCounts
