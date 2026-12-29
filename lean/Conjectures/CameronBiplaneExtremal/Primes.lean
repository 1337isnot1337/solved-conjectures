import Conjectures.CameronBiplaneExtremal.Kernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Primes in residue classes in short multiplicative intervals

For a unit `a` modulo `q` and `ε > 0`, every interval `(x, (1 + ε) x]` with `x` large contains a
prime `p ≡ a (mod q)`. This is the consequence of the prime number theorem for arithmetic
progressions that the written proof uses. The proof is the Wiener-Ikehara argument, started from
Mathlib's continuous extension of `L(s) - φ(q)⁻¹ / (s - 1)` to the closed half plane `1 ≤ re s`.
-/

namespace CameronBiplaneExtremal

open MeasureTheory Filter Topology Set Complex
open ArithmeticFunction.vonMangoldt
open scoped Interval

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- `2 (1 - t / T) Re (e^{ity} g(t))` integrated over `[0, T]`. -/
noncomputable def pair (T y : ℝ) (g : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..T, 2 * (1 - t / T) * (exp (t * y * I) * g t).re

lemma pair_continuous {T y : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous fun t : ℝ => 2 * (1 - t / T) * (exp (t * y * I) * g t).re := by fun_prop

omit [NeZero q] in
/-- The Dirichlet series side of the smoothed identity. -/
lemma pair_LSeries {T y σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ => residueClass a n / (n : ℝ) ^ σ * fejer T (y - Real.log n))
      (pair T y fun t => LSeries (fun n => (residueClass a n : ℂ)) (σ + t * I)) := by
  have hs : ∀ t : ℝ, LSeriesSummable (fun n => (residueClass a n : ℂ)) (σ + t * I) := fun t =>
    LSeriesSummable_of_abscissaOfAbsConv_lt_re <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by simpa using mod_cast hσ)
  have hterm : ∀ (n : ℕ) (t : ℝ),
      (exp (t * y * I) * LSeries.term (fun n => (residueClass a n : ℂ)) (σ + t * I) n).re
        = residueClass a n / (n : ℝ) ^ σ * Real.cos (t * (y - Real.log n)) := by
    intro n t
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero]
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      rw [LSeries.term_of_ne_zero hn.ne']
      have h1 : (n : ℂ) ^ (σ + t * I : ℂ) = ((n : ℝ) ^ σ : ℝ) * exp (t * Real.log n * I) := by
        rw [cpow_add _ _ hn0, ofReal_cpow hnr.le, cpow_def_of_ne_zero hn0 (t * I)]
        congr 2
        rw [← ofReal_natCast, ← ofReal_log hnr.le]
        ring
      have h2 : exp (t * y * I) * ((residueClass a n : ℂ) / (n : ℂ) ^ (σ + t * I : ℂ))
          = ((residueClass a n / (n : ℝ) ^ σ : ℝ) : ℂ)
            * exp ((t * (y - Real.log n) : ℝ) * I) := by
        rw [h1]
        have : exp ((t * (y - Real.log n) : ℝ) * I)
            = exp (t * y * I) / exp (t * Real.log n * I) := by
          rw [← exp_sub]; congr 1; push_cast; ring
        rw [this]
        push_cast
        field_simp
      rw [h2, re_ofReal_mul, exp_ofReal_mul_I_re]
  have hre : ∀ t : ℝ, (exp (t * y * I) * LSeries (fun n => (residueClass a n : ℂ)) (σ + t * I)).re
      = ∑' n : ℕ, residueClass a n / (n : ℝ) ^ σ * Real.cos (t * (y - Real.log n)) := by
    intro t
    rw [LSeries, ← tsum_mul_left, re_tsum ((hs t).mul_left _)]
    exact tsum_congr fun n => hterm n t
  have habs : Summable fun n : ℕ => residueClass a n / (n : ℝ) ^ σ := by
    refine LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hσ
  have hnn : ∀ n : ℕ, 0 ≤ residueClass a n / (n : ℝ) ^ σ := fun n =>
    div_nonneg (residueClass_nonneg a n) (by positivity)
  have := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := T)
    (F := fun (n : ℕ) (t : ℝ) => 2 * (1 - t / T) *
      (residueClass a n / (n : ℝ) ^ σ * Real.cos (t * (y - Real.log n))))
    (f := fun t => 2 * (1 - t / T) *
      (exp (t * y * I) * LSeries (fun n => (residueClass a n : ℂ)) (σ + t * I)).re)
    (bound := fun n t => |2 * (1 - t / T)| * (residueClass a n / (n : ℝ) ^ σ))
    (fun n => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => ae_of_all _ fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul (residueClass a n / (n : ℝ) ^ σ), abs_of_nonneg (hnn n)]
      gcongr
      exact mul_le_of_le_one_right (hnn n) (Real.abs_cos_le_one _))
    (ae_of_all _ fun t _ => habs.mul_left _)
    (by
      simp_rw [tsum_mul_left]
      exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (ae_of_all _ fun t _ => by
      rw [hre]
      refine (Summable.hasSum ?_).mul_left _
      refine Summable.of_norm_bounded habs fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn n)]
      exact mul_le_of_le_one_right (hnn n) (Real.abs_cos_le_one _))
  convert! this using 2 with n
  rw [fejer, ← intervalIntegral.integral_const_mul]
  congr 1; ext t; ring

/-- The pole side of the smoothed identity. -/
lemma pair_pole {T y η : ℝ} (hη : 0 < η) (hT : 0 < T) :
    pair T y (fun t => 1 / (η + t * I)) = ∫ v in Ioi (0 : ℝ), Real.exp (-η * v) * fejer T (y - v) := by
  have h1 : ∀ t : ℝ, (exp (t * y * I) * (1 / (η + t * I))).re
      = ∫ v in Ioi (0 : ℝ), Real.exp (-η * v) * Real.cos (t * (y - v)) := by
    intro t
    have hre : (-(η + t * I : ℂ)).re < 0 := by simpa using hη
    have h2 := integral_exp_mul_complex_Ioi hre 0
    have h3 : exp (t * y * I) * (1 / (η + t * I))
        = ∫ v in Ioi (0 : ℝ), exp (t * y * I) * exp (-(η + t * I : ℂ) * v) := by
      rw [integral_const_mul, h2]
      rw [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
    have hi := (integrableOn_exp_mul_complex_Ioi hre 0).const_mul (exp (t * y * I))
    rw [h3, ← RCLike.re_eq_complex_re, ← integral_re hi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have : exp (t * y * I) * exp (-(η + t * I : ℂ) * v)
        = (Real.exp (-η * v) : ℂ) * exp ((t * (y - v) : ℝ) * I) := by
      rw [← exp_add, ofReal_exp, ← exp_add]; congr 1; push_cast; ring
    simp only [this, RCLike.re_eq_complex_re]
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  unfold pair
  simp_rw [h1, ← integral_const_mul]
  rw [intervalIntegral.integral_of_le hT.le, integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [fejer, intervalIntegral.integral_of_le hT.le, ← integral_const_mul]
    congr 1; ext t; ring
  · have hd : Integrable (fun p : ℝ × ℝ => 2 * Real.exp (-η * p.2))
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioi 0))) := by
      have := (integrable_const (μ := volume.restrict (Ioc (0 : ℝ) T)) (2 : ℝ)).mul_prod
        (integrableOn_exp_mul_Ioi (show -η < 0 by linarith) 0)
      simpa using this
    refine hd.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)).mono fun p hp => ?_
    have h0 : 0 ≤ p.1 / T := div_nonneg hp.1.1.le hT.le
    have h4 : p.1 / T ≤ 1 := (div_le_one hT).2 hp.1.2
    rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_mul (Real.exp _),
      abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (show 0 ≤ 2 * (1 - p.1 / T) by linarith)]
    have h5 := Real.abs_cos_le_one (p.1 * (y - p.2))
    have h6 := Real.exp_pos (-η * p.2)
    calc 2 * (1 - p.1 / T) * (Real.exp (-η * p.2) * |Real.cos (p.1 * (y - p.2))|)
        ≤ 2 * 1 * (Real.exp (-η * p.2) * 1) := by
          gcongr
          linarith
      _ = _ := by ring

/-- The pole contributes at least a fixed amount. -/
lemma pole_lower {T y η : ℝ} (hη : 0 < η) (hT : 1 ≤ T) (hy : 1 ≤ y) :
    Real.exp (-η * (y + 1)) ≤ ∫ v in Ioi (0 : ℝ), Real.exp (-η * v) * fejer T (y - v) := by
  have hT0 : 0 < T := by linarith
  have h1T : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hT
  have hint : IntegrableOn (fun v => Real.exp (-η * v) * fejer T (y - v)) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show -η < 0 by linarith) 0).mul_const T)
      (Continuous.aestronglyMeasurable
        (by have := continuous_fejer (T := T); fun_prop)) (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (fejer_nonneg hT0 _))]
    exact mul_le_mul_of_nonneg_left (fejer_le hT0 _) (Real.exp_pos _).le
  have hsub : Ioc (y - 1 / T) (y + 1 / T) ⊆ Ioi (0 : ℝ) := fun v hv => by
    have := hv.1
    simp only [mem_Ioi]; linarith
  have h2 : ∫ v in Ioc (y - 1 / T) (y + 1 / T), Real.exp (-η * (y + 1)) * (T / 2)
      ≤ ∫ v in Ioc (y - 1 / T) (y + 1 / T), Real.exp (-η * v) * fejer T (y - v) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc fun v hv => ?_
    have h3 : |y - v| ≤ 1 / T := abs_le.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (half_le_fejer hT0 h3) (by positivity)
      (Real.exp_pos _).le
    nlinarith [hv.2]
  have h4 : ∫ v in Ioc (y - 1 / T) (y + 1 / T), Real.exp (-η * (y + 1)) * (T / 2)
      = Real.exp (-η * (y + 1)) := by
    rw [← intervalIntegral.integral_of_le (by have : 0 < 1 / T := by positivity
                                              linarith), intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [← h4]
  exact h2.trans (setIntegral_mono_set hint
    (ae_of_all _ fun v => mul_nonneg (Real.exp_pos _).le (fejer_nonneg hT0 _))
    (ae_of_all _ hsub))

/-- The regular part, on the closed half plane. -/
lemma continuousOn_regular (a : ZMod q) :
    ContinuousOn (fun p : ℝ × ℝ => LFunctionResidueClassAux a (p.1 + p.2 * I)) (Ici 1 ×ˢ univ) := by
  refine (continuousOn_LFunctionResidueClassAux a).comp (Continuous.continuousOn (by fun_prop)) ?_
  intro p hp
  simpa using hp.1

lemma pair_split (ha : IsUnit a) {T y σ : ℝ} (hσ : 1 < σ) :
    pair T y (fun t => LSeries (fun n => (residueClass a n : ℂ)) (σ + t * I))
      = (q.totient : ℝ)⁻¹ * pair T y (fun t => 1 / ((σ - 1 : ℝ) + t * I))
        + pair T y (fun t => LFunctionResidueClassAux a (σ + t * I)) := by
  have hc : Continuous fun t : ℝ => LFunctionResidueClassAux a (σ + t * I) :=
    (continuousOn_regular a).comp_continuous (f := fun t : ℝ => (σ, t)) (by fun_prop)
      fun t => ⟨hσ.le, trivial⟩
  have hne : ∀ t : ℝ, ((σ - 1 : ℝ) + t * I : ℂ) ≠ 0 := fun t h => by
    have := congrArg re h
    simp at this
    linarith
  have hd : Continuous fun t : ℝ => (1 : ℂ) / ((σ - 1 : ℝ) + t * I) :=
    continuous_const.div (by fun_prop) hne
  unfold pair
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((pair_continuous hd).const_mul _ |>.intervalIntegrable _ _)
    ((pair_continuous hc).intervalIntegrable _ _)]
  congr 1; ext t
  beta_reduce
  have h := eqOn_LFunctionResidueClassAux ha (x := σ + t * I) (by simpa using hσ)
  rw [h]
  beta_reduce
  have h2 : (σ + t * I - 1 : ℂ) = (σ - 1 : ℝ) + t * I := by push_cast; ring
  have h3 : exp (t * y * I) * LSeries (fun n => (residueClass a n : ℂ)) (σ + t * I)
      = ((q.totient : ℝ)⁻¹ : ℝ) * (exp (t * y * I) * (1 / ((σ - 1 : ℝ) + t * I)))
        + exp (t * y * I) * (LSeries (fun n => (residueClass a n : ℂ)) (σ + t * I)
          - (q.totient : ℂ)⁻¹ / ((σ - 1 : ℝ) + t * I)) := by
    push_cast; ring
  rw [h2, h3, add_re, re_ofReal_mul]
  ring

lemma pair_regular_tendsto {T y : ℝ} :
    Tendsto (fun σ : ℝ => pair T y (fun t => LFunctionResidueClassAux a (σ + t * I))) (𝓝[>] 1)
      (𝓝 (pair T y fun t => LFunctionResidueClassAux a (1 + t * I))) := by
  have hK : IsCompact (Icc (1 : ℝ) 2 ×ˢ [[(0 : ℝ), T]]) := isCompact_Icc.prod isCompact_uIcc
  have hc := (continuousOn_regular a).mono
    (show Icc (1 : ℝ) 2 ×ˢ [[(0 : ℝ), T]] ⊆ _ from fun p hp => ⟨hp.1.1, trivial⟩)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 1, σ ∈ Ioc (1 : ℝ) 2 := Ioc_mem_nhdsGT (by norm_num)
  unfold pair
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => |2 * (1 - t / T)| * C) ?_ ?_ (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  · filter_upwards [hev] with σ hσ
    have : Continuous fun t : ℝ => LFunctionResidueClassAux a (σ + t * I) :=
      (continuousOn_regular a).comp_continuous (f := fun t : ℝ => (σ, t)) (by fun_prop)
        fun t => ⟨hσ.1.le, trivial⟩
    exact (pair_continuous this).aestronglyMeasurable
  · filter_upwards [hev] with σ hσ
    refine ae_of_all _ fun t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, show (t * y * I : ℂ) = (t * y : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
    exact hC (σ, t) ⟨⟨hσ.1.le, hσ.2⟩, uIoc_subset_uIcc ht⟩
  · refine ae_of_all _ fun t _ => ?_
    refine Tendsto.const_mul _ ((continuous_re.tendsto _).comp (Tendsto.const_mul _ ?_))
    have h1 := (continuousOn_regular a) (1, t) ⟨self_mem_Ici, trivial⟩
    have h2 : Tendsto (fun σ : ℝ => (σ, t)) (𝓝[>] 1) (𝓝[Ici 1 ×ˢ univ] (1, t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Continuous.tendsto (by fun_prop) (1 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [hev] with σ hσ using ⟨hσ.1.le, trivial⟩
    simpa [Function.comp_def] using h1.tendsto.comp h2

/-- Riemann-Lebesgue for the regular part. -/
lemma pair_regular_atTop {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun y : ℝ => pair T y fun t => LFunctionResidueClassAux a (1 + t * I)) atTop (𝓝 0) := by
  have hc : Continuous fun t : ℝ => LFunctionResidueClassAux a (1 + t * I) := by
    have := (continuousOn_regular a).comp_continuous (f := fun t : ℝ => ((1 : ℝ), t))
      (by fun_prop) fun t => ⟨self_mem_Ici, trivial⟩
    simpa [Function.comp_def] using this
  let g : ℝ → ℂ := (Ioc 0 T).indicator
    fun t => (2 * (1 - t / T) : ℝ) * LFunctionResidueClassAux a (1 + t * I)
  have hg : IntegrableOn (fun t : ℝ => ((2 * (1 - t / T) : ℝ) : ℂ) *
      LFunctionResidueClassAux a (1 + t * I)) (Ioc 0 T) :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h1 := Real.tendsto_integral_exp_smul_cocompact g
  have h2 : Tendsto (fun y : ℝ => -(y / (2 * Real.pi))) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atBot_le_cocompact
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))
  have h3 := (continuous_re.tendsto _).comp (h1.comp h2)
  rw [zero_re] at h3
  refine h3.congr fun y => ?_
  simp only [Function.comp_apply, pair]
  have h4 : ∀ v : ℝ, (Real.fourierChar (-(v * -(y / (2 * Real.pi)))) • g v : ℂ)
      = (Ioc 0 T).indicator (fun t => exp (t * y * I) *
        (((2 * (1 - t / T) : ℝ) : ℂ) * LFunctionResidueClassAux a (1 + t * I))) v := by
    intro v
    by_cases hv : v ∈ Ioc 0 T
    · simp only [g, indicator_of_mem hv]
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2
      push_cast
      field_simp
    · simp only [g, indicator_of_notMem hv, smul_zero]
  simp_rw [h4]
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hT,
    ← RCLike.re_eq_complex_re, ← integral_re]
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [RCLike.re_eq_complex_re]
    rw [mul_left_comm, re_ofReal_mul]
  · exact ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- For a unit `a` modulo `q` and `ε > 0`, every interval `(x, (1 + ε) x]` with `x` large contains a
prime congruent to `a` modulo `q`. -/
theorem exists_prime_in_short_interval (ha : IsUnit a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ x < p ∧ (p : ℝ) ≤ (1 + ε) * x := by
  set c : ℝ := (q.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (mod_cast q.totient.pos_of_neZero)
  set δ : ℝ := Real.log (1 + ε) / 2
  have hδ : 0 < δ := by have := Real.log_pos (show 1 < 1 + ε by linarith); positivity
  obtain ⟨C, hC, hsm⟩ := exists_smooth_bound
  set D : ℝ := 1 + 1 / δ ^ 2
  have hD : 0 < D := by positivity
  set T : ℝ := max 1 (32 * D * C / c)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have hTc : 4 * D / T * C ≤ c / 8 := by
    have h : 32 * D * C / c ≤ T := le_max_right _ _
    rw [div_le_iff₀ hc] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0]
    linarith
  -- the prime powers
  set w : ℕ → ℝ := fun n => (if n.Prime then 0 else residueClass a n) / n
  have hw : Summable w := summable_residueClass_non_primes_div a
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    simp only [w]; split_ifs
    · simp
    · exact div_nonneg (residueClass_nonneg a n) (by positivity)
  have htail : ∀ᶠ N : ℕ in atTop, ∑' n, w (n + N) < c / (8 * T) :=
    (tendsto_order.1 (tendsto_sum_nat_add w)).2 _ (by positivity)
  obtain ⟨N, hN⟩ := htail.exists
  -- the choice of `y`
  have hy : Tendsto (fun x : ℝ => Real.log x + δ) atTop atTop :=
    tendsto_atTop_add_const_right _ _ Real.tendsto_log_atTop
  have hE := hy.eventually ((tendsto_order.1 (pair_regular_atTop (a := a) hT0.le)).1 (-(c / 8))
    (by linarith))
  filter_upwards [hE, eventually_ge_atTop (N : ℝ), eventually_ge_atTop (Real.exp 1)]
    with x hEx hxN hx1
  by_contra hno
  push Not at hno
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx1
  set y := Real.log x + δ
  have hy1 : 1 ≤ y := by
    have := (Real.le_log_iff_exp_le hx0).2 hx1
    simp only [y]; linarith
  -- the choice of `σ`
  have hσ : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      -(c / 4) < pair T y (fun t => LFunctionResidueClassAux a (σ + t * I)) :=
    (tendsto_order.1 pair_regular_tendsto).1 _ (by linarith)
  have hσ2 : ∀ᶠ σ : ℝ in 𝓝[>] 1, 3 / 4 < Real.exp (-(σ - 1) * (y + 1)) := by
    have : Tendsto (fun σ : ℝ => Real.exp (-(σ - 1) * (y + 1))) (𝓝[>] 1) (𝓝 1) := by
      have h : Continuous fun σ : ℝ => Real.exp (-(σ - 1) * (y + 1)) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (tendsto_order.1 this).1 _ (by norm_num)
  obtain ⟨σ, ⟨h1, h2⟩, hσ1⟩ := ((hσ.and hσ2).and self_mem_nhdsWithin).exists
  replace hσ1 : 1 < σ := hσ1
  -- the lower bound
  have hlow : c / 2 < pair T y fun t => LSeries (fun n => (residueClass a n : ℂ)) (σ + t * I) := by
    rw [pair_split ha hσ1, pair_pole (by linarith) hT0]
    have := pole_lower (T := T) (y := y) (η := σ - 1) (by linarith) hT1 hy1
    have h3 := mul_lt_mul_of_pos_left (h2.trans_le this) hc
    linarith
  -- the upper bound
  have hsum := pair_LSeries (a := a) (T := T) (y := y) hσ1
  set v : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n / n / (1 + (Real.log n - y) ^ 2)
  have hv0 : ∀ n, 0 ≤ v n := fun n => div_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (by positivity)
  have hv : Summable v := summable_of_sum_le hv0 (hsm y)
  have hvC : ∑' n, v n ≤ C := Real.tsum_le_of_sum_le hv0 (hsm y)
  have hterm : ∀ n : ℕ, residueClass a n / (n : ℝ) ^ σ * fejer T (y - Real.log n)
      ≤ 4 * D / T * v n + T * (if N ≤ n then w n else 0) := by
    intro n
    have hi0 : 0 ≤ T * (if N ≤ n then w n else 0) := by
      split_ifs
      · exact mul_nonneg hT0.le (hw0 n)
      · simp
    have hv1 : 0 ≤ 4 * D / T * v n := mul_nonneg (by positivity) (hv0 n)
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [residueClass_apply_zero, zero_div, zero_mul]; linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have hr0 := residueClass_nonneg a n
    have hle : residueClass a n / (n : ℝ) ^ σ ≤ residueClass a n / n := by
      refine div_le_div_of_nonneg_left hr0 hn0 ?_
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hσ1.le
    by_cases hin : x < n ∧ (n : ℝ) ≤ (1 + ε) * x
    · by_cases hpr : n.Prime
      · have hna : (n : ZMod q) ≠ a := fun h => (hno n hpr h hin.1).not_ge hin.2
        have : residueClass a n = 0 := by
          rw [residueClass]; exact indicator_of_notMem (s := {n : ℕ | (n : ZMod q) = a}) hna _
        rw [this]; simp only [zero_div, zero_mul]; linarith
      · have hNn : N ≤ n := by exact_mod_cast (hxN.trans hin.1.le)
        have hwn : w n = residueClass a n / n := by simp [w, hpr]
        rw [ite_eq_left hNn, hwn]
        calc _ ≤ residueClass a n / n * T :=
              mul_le_mul hle (fejer_le hT0 _) (fejer_nonneg hT0 _) (by positivity)
          _ ≤ _ := by linarith
    · have hd : δ ≤ |y - Real.log n| := by
        rw [not_and_or, not_lt, not_le] at hin
        rcases hin with h | h
        · have := Real.log_le_log hn0 h
          refine le_trans ?_ (le_abs_self _)
          simp only [y]; linarith
        · have := Real.log_le_log (by positivity) h.le
          rw [Real.log_mul (by positivity) hx0.ne'] at this
          refine le_trans ?_ (neg_abs_le _ |> neg_le.1)
          simp only [y, δ] at this ⊢; linarith
      have hne : y - Real.log n ≠ 0 := fun h => by rw [h, abs_zero] at hd; linarith
      have hK := fejer_le_div hT0 hne
      set d := y - Real.log n
      have hd2 : δ ^ 2 ≤ d ^ 2 := by rw [← sq_abs d]; gcongr
      have hdpos : 0 < d ^ 2 := by positivity
      have hK2 : fejer T d ≤ 4 * D / T / (1 + d ^ 2) := by
        refine hK.trans ?_
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 ≤ 1 / δ ^ 2 * d ^ 2 := by
          rw [div_mul_eq_mul_div, one_mul, one_le_div (by positivity)]; exact hd2
        have h5 : 1 + d ^ 2 ≤ D * d ^ 2 := by simp only [D]; linarith
        calc 4 * (T * (1 + d ^ 2)) ≤ 4 * (T * (D * d ^ 2)) := by gcongr
          _ = _ := by ring
      have hrL : residueClass a n ≤ ArithmeticFunction.vonMangoldt n := by
        rw [residueClass]
        exact indicator_le_self' (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) _
      calc _ ≤ ArithmeticFunction.vonMangoldt n / n * (4 * D / T / (1 + d ^ 2)) := by
            refine mul_le_mul (hle.trans (by gcongr)) hK2 (fejer_nonneg hT0 _) ?_
            exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hn0.le
        _ = 4 * D / T * v n := by
            simp only [v, d, ← neg_sub y (Real.log n), neg_sq]; ring
        _ ≤ _ := by linarith
  have hw2 : Summable fun n : ℕ => if N ≤ n then w n else 0 :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [hw0])
      (fun n => by split_ifs <;> simp [hw0]) hw
  have hw3 : ∑' n : ℕ, (if N ≤ n then w n else 0) < c / (8 * T) := by
    have h0 : ∑ n ∈ Finset.range N, (if N ≤ n then w n else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => ite_eq_right (not_le.2 (Finset.mem_range.1 hn))
    rw [← hw2.sum_add_tsum_nat_add N, h0, zero_add]
    simpa using hN
  have hup := hsum.tsum_eq ▸ hsum.summable.tsum_le_tsum hterm
    ((hv.mul_left _).add (hw2.mul_left _))
  rw [(hv.mul_left _).tsum_add (hw2.mul_left _), tsum_mul_left, tsum_mul_left] at hup
  have h6 : 4 * D / T * ∑' n, v n ≤ c / 8 :=
    (mul_le_mul_of_nonneg_left hvC (by positivity)).trans hTc
  have h7 : T * ∑' n : ℕ, (if N ≤ n then w n else 0) ≤ c / 8 := by
    calc _ ≤ T * (c / (8 * T)) := by gcongr
      _ = _ := by field_simp
  linarith

end CameronBiplaneExtremal
