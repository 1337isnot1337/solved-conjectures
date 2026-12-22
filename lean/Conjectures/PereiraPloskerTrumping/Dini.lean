module

public import Conjectures.PereiraPloskerTrumping.Cutoff
public import Conjectures.PereiraPloskerTrumping.Tauber

/-! # Summable low-frequency control makes the cumulative sum integrable -/

@[expose] public section

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff

namespace PereiraPloskerTrumping

/-- The characteristic function `∑ aₙ e^{2πi x λₙ}`. -/
noncomputable def GG (a lam : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' n, (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * lam n)

lemma summable_mul_bdd {a : ℕ → ℝ} (ha : Summable fun n => |a n|) {f : ℕ → ℂ} {C : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ C) : Summable fun n => (a n : ℂ) * f n := by
  refine Summable.of_norm_bounded (ha.mul_right C) fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf n) (abs_nonneg _)

lemma fourier_kernel_integrable {f : ℝ → ℂ} (hf : Integrable f) (s : ℝ) :
    Integrable fun v : ℝ => Real.fourierChar (-(v * s)) • f v := by
  simpa only [mul_comm] using! (Real.fourierIntegral_convergent_iff s).2 hf

/-- Interchange of the exponential sum and the Fourier integral. -/
lemma fourier_translates {a lam : ℕ → ℝ} (ha : Summable fun n => |a n|) {f : ℝ → ℂ}
    (hf : Integrable f) (t : ℝ) :
    ∑' n, (a n : ℂ) * 𝓕 f (t - lam n) = 𝓕 (fun x => f x * GG a lam x) t := by
  set F : ℕ → ℝ → ℂ := fun n x => (a n : ℂ) * (Real.fourierChar (-(x * (t - lam n))) • f x) with hF
  have hint : ∀ n, Integrable (F n) := fun n =>
    (fourier_kernel_integrable hf (t - lam n)).const_mul _
  have hn : ∀ n, ∫ x, ‖F n x‖ = |a n| * ∫ x, ‖f x‖ := fun n => by
    rw [← integral_const_mul]
    congr 1; funext x
    rw [hF]; dsimp only
    rw [norm_mul, Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hs : Summable fun n => ∫ x, ‖F n x‖ := by simp only [hn]; exact ha.mul_right _
  have h := (hasSum_integral_of_summable_integral_norm hint hs).tsum_eq
  have e1 : ∀ n, ∫ x, F n x = (a n : ℂ) * 𝓕 f (t - lam n) := fun n => by
    rw [hF]; dsimp only
    rw [integral_const_mul, Real.fourier_real_eq]
  simp only [e1] at h
  rw [h, Real.fourier_real_eq]
  congr 1; funext x
  rw [GG, hF, ← tsum_mul_left, Circle.smul_def, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply]
  have : Complex.exp (((2 * Real.pi * -(x * (t - lam n)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * -(x * t) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * x * lam n) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

namespace Cutoff

variable {b : ℝ} (χ : Cutoff b)

/-- The remainder piece at dyadic scale `j`. -/
noncomputable def EE (q : ℝ → ℂ) (j : ℕ) (x : ℝ) : ℂ := χ.rho (2 ^ j) x * q x

lemma EE_far (hb : 0 < b) (q : ℝ → ℂ) (j : ℕ) {x : ℝ} (h : b / 2 ^ j ≤ |x|) : χ.EE q j x = 0 := by
  rw [EE, χ.rho_far hb (by positivity) h]; simp

lemma EE_near (q : ℝ → ℂ) (j : ℕ) {x : ℝ} (h : |x| ≤ b / (4 * 2 ^ j)) : χ.EE q j x = 0 := by
  rw [EE, χ.rho_near (by positivity) h]; simp

/-- The local control used at low frequencies. -/
structure Control (b : ℝ) (q : ℝ → ℂ) (w : ℕ → ℝ) : Prop where
  diff : ∀ x, x ≠ 0 → |x| < 2 * b → DifferentiableAt ℝ q x
  bound : ∀ j x, x ≠ 0 → |x| ≤ b / 2 ^ j → ‖q x‖ ≤ w j
  bound' : ∀ j x, x ≠ 0 → |x| ≤ b / 2 ^ j → ‖deriv q x‖ ≤ 2 * w j / |x|
  nonneg : ∀ j, 0 ≤ w j
  summable : Summable w

variable {q : ℝ → ℂ} {w : ℕ → ℝ}

lemma EE_hasDerivAt (hq : Control b q w) (j : ℕ) {x : ℝ} (h0 : x ≠ 0)
    (hx : |x| < 2 * b) : HasDerivAt (χ.EE q j)
      (((deriv (χ.rho (2 ^ j)) x : ℝ) : ℂ) * q x + χ.rho (2 ^ j) x * deriv q x) x := by
  have h1 : HasDerivAt (χ.rho (2 ^ j)) (deriv (χ.rho (2 ^ j)) x) x :=
    ((χ.rho_smooth (2 ^ j)).differentiable (by simp) x).hasDerivAt
  exact h1.ofReal_comp.mul (hq.diff x h0 hx).hasDerivAt

lemma EE_eventually_far (hb : 0 < b) (q : ℝ → ℂ) (j : ℕ) {x : ℝ} (h : b / 2 ^ j < |x|) :
    χ.EE q j =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with y hy
  exact χ.EE_far hb q j (le_of_lt hy)

lemma EE_eventually_near (q : ℝ → ℂ) (j : ℕ) {x : ℝ} (h : |x| < b / (4 * 2 ^ j)) :
    χ.EE q j =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with y hy
  exact χ.EE_near q j (le_of_lt hy)

lemma EE_differentiable (hb : 0 < b) (hq : Control b q w) (j : ℕ) :
    Differentiable ℝ (χ.EE q j) := by
  intro x
  have hc : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  by_cases h0 : x = 0
  · exact (differentiableAt_const _).congr_of_eventuallyEq
      (χ.EE_eventually_near q j (by rw [h0, abs_zero]; positivity))
  · by_cases hx : |x| < 2 * b
    · exact (χ.EE_hasDerivAt hq j h0 hx).differentiableAt
    · refine (differentiableAt_const _).congr_of_eventuallyEq (χ.EE_eventually_far hb q j ?_)
      have : b / 2 ^ j ≤ b := div_le_self hb.le hc
      linarith

lemma EE_integrable (hb : 0 < b) (hq : Control b q w) (j : ℕ) : Integrable (χ.EE q j) :=
  (χ.EE_differentiable hb hq j).continuous.integrable_of_hasCompactSupport
    (compact_of_far fun _ h => χ.EE_far hb q j h)

lemma EE_fourier (hb : 0 < b) (hq : Control b q w) : ∃ K, 0 < K ∧ ∀ j,
    Integrable (𝓕 (χ.EE q j)) ∧ ∫ t, ‖𝓕 (χ.EE q j) t‖ ≤ 4 * (K * (w j + (1 / 2) ^ j)) := by
  obtain ⟨M, hM0, hM⟩ := χ.exists_deriv_bound
  refine ⟨b * M + 8, by positivity, fun j => ?_⟩
  set c : ℝ := 2 ^ j with hc
  have hc0 : 0 < c := by positivity
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hw := hq.nonneg j
  have hhalf : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hK : 1 ≤ b * M + 8 := by nlinarith [mul_nonneg hb.le hM0]
  have hA : 0 < (b * M + 8) * (w j + (1 / 2) ^ j) := by positivity
  have hwA : w j ≤ (b * M + 8) * (w j + (1 / 2) ^ j) := by nlinarith
  refine integrable_fourier_of_scale (r := b / c) (by positivity) hA
    (χ.EE_differentiable hb hq j) (fun x hx => χ.EE_far hb q j hx.le)
    (fun x hx => ?_) (fun x => ?_) (fun x => ?_)
  · rw [(χ.EE_eventually_far hb q j hx).deriv_eq]; simp
  · by_cases h : x = 0 ∨ b / c ≤ |x|
    · have : χ.EE q j x = 0 := by
        rcases h with h | h
        · exact χ.EE_near q j (by rw [h, abs_zero]; positivity)
        · exact χ.EE_far hb q j h
      rw [this, norm_zero]; exact hA.le
    · push Not at h
      refine le_trans ?_ hwA
      rw [EE, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ 1 * w j := mul_le_mul (χ.rho_abs_le _ _) (hq.bound j x h.1 h.2.le)
            (norm_nonneg _) zero_le_one
        _ = w j := one_mul _
  · by_cases hn : |x| < b / (4 * c)
    · rw [(χ.EE_eventually_near q j hn).deriv_eq]
      simp only [deriv_const, norm_zero]; positivity
    by_cases hf : b / c < |x|
    · rw [(χ.EE_eventually_far hb q j hf).deriv_eq]
      simp only [deriv_const, norm_zero]; positivity
    have hn := not_lt.1 hn
    have hf := not_lt.1 hf
    have hx0 : 0 < |x| := lt_of_lt_of_le (by positivity) hn
    have h0 : x ≠ 0 := abs_pos.1 hx0
    have hx2 : |x| < 2 * b := by
      have : b / c ≤ b := div_le_self hb.le hc1
      linarith
    rw [(χ.EE_hasDerivAt hq j h0 hx2).deriv]
    have b1 := hq.bound j x h0 hf
    have b2 := hq.bound' j x h0 hf
    have b3 : 2 * w j / |x| ≤ 2 * w j / (b / (4 * c)) := by gcongr
    have b4 : 2 * w j / (b / (4 * c)) = 8 * w j * c / b := by field_simp; ring
    calc _ ≤ (c * M) * w j + 1 * (8 * w j * c / b) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
          refine add_le_add (mul_le_mul (hM c hc0 x) b1 (norm_nonneg _) (by positivity))
            (mul_le_mul (χ.rho_abs_le _ _) (b2.trans (b3.trans b4.le)) (norm_nonneg _) zero_le_one)
      _ = (b * M + 8) * w j / (b / c) := by field_simp
      _ ≤ (b * M + 8) * (w j + (1 / 2) ^ j) / (b / c) := by gcongr; linarith

variable {a lam : ℕ → ℝ}

/-- One dyadic step of the smoothed cumulative sum. -/
lemma step_identity (hb : 0 < b) (hq : Control b q w) (ha : Summable fun n => |a n|) {d : ℂ}
    (hG : ∀ x, x ≠ 0 → |x| < 2 * b → GG a lam x = (-2 * Real.pi * Complex.I * x) * (d + q x))
    (j : ℕ) (t : ℝ) :
    ∑' n, (a n : ℂ) * (χ.P ((t - lam n) / 2 ^ j) - χ.P ((t - lam n) / 2 ^ (j + 1))) =
      d * (((2 : ℂ) ^ j)⁻¹ * χ.p (t / 2 ^ j) - ((2 : ℂ) ^ (j + 1))⁻¹ * χ.p (t / 2 ^ (j + 1))) +
        𝓕 (χ.EE q j) t := by
  have hc0 : (0 : ℝ) < 2 ^ j := by positivity
  have hc1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have e1 : ∀ n, χ.P ((t - lam n) / 2 ^ j) - χ.P ((t - lam n) / 2 ^ (j + 1)) =
      𝓕 (χ.sig (2 ^ j)) (t - lam n) := fun n => by
    rw [χ.sig_fourier hb hc0, pow_succ']
  simp only [e1]
  rw [fourier_translates ha (χ.sig_integrable hb hc0)]
  have e2 : (fun x => χ.sig (2 ^ j) x * GG a lam x) =
      fun x => d * (χ.rho (2 ^ j) x : ℂ) + χ.EE q j x := by
    funext x
    by_cases h0 : x = 0
    · have : χ.rho (2 ^ j) x = 0 := χ.rho_near hc0 (by rw [h0, abs_zero]; positivity)
      simp [sig, EE, this]
    by_cases hx : |x| < 2 * b
    · rw [hG x h0 hx, sig, EE]
      have h0' : (x : ℂ) ≠ 0 := by exact_mod_cast h0
      field_simp
    · have : χ.rho (2 ^ j) x = 0 := χ.rho_far hb hc0 (by
        have : b / 2 ^ j ≤ b := div_le_self hb.le hc1
        linarith)
      simp [sig, EE, this]
  have hrho : Integrable fun x => (χ.rho (2 ^ j) x : ℂ) :=
    (Complex.continuous_ofReal.comp (χ.rho_smooth (2 ^ j)).continuous).integrable_of_hasCompactSupport
      (compact_of_far (r := b / 2 ^ j) fun x h => by simp [χ.rho_far hb hc0 h])
  have h3 := χ.rho_fourier hc0 t
  rw [Real.fourier_real_eq] at h3
  rw [e2, Real.fourier_real_eq, Real.fourier_real_eq]
  simp only [smul_add]
  rw [integral_add (fourier_kernel_integrable (hrho.const_mul d) t)
    (fourier_kernel_integrable (χ.EE_integrable hb hq j) t)]
  congr 1
  have e4 : ∀ v : ℝ, Real.fourierChar (-(v * t)) • (d * (χ.rho (2 ^ j) v : ℂ)) =
      d * (Real.fourierChar (-(v * t)) • (χ.rho (2 ^ j) v : ℂ)) := fun v => by
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  simp only [e4]
  rw [integral_const_mul, h3]
  push_cast
  rw [pow_succ', pow_succ']

end Cutoff

/-- **Low-frequency criterion.**  If `∑ aₙ = 0` and the characteristic function divided by
`-2πix` differs from a constant by a dyadically summable controlled remainder, the cumulative sum
is integrable. -/
theorem integrable_cum_of_control {a lam : ℕ → ℝ} (ha : Summable fun n => |a n|)
    (h0 : ∑' n, a n = 0) {b : ℝ} (hb : 0 < b) {q : ℝ → ℂ} {w : ℕ → ℝ}
    (hq : Cutoff.Control b q w) {d : ℂ}
    (hG : ∀ x, x ≠ 0 → |x| < 2 * b → GG a lam x = (-2 * Real.pi * Complex.I * x) * (d + q x)) :
    Integrable (cum a lam) := by
  obtain ⟨χ⟩ := exists_cutoff hb
  obtain ⟨C, hC⟩ := χ.P_bound
  obtain ⟨K, hK, hE⟩ := χ.EE_fourier hb hq
  -- the smoothed sum
  set S : ℝ → ℂ := fun t => ∑' n, (a n : ℂ) * χ.P (t - lam n) with hS
  set T : ℕ → ℝ → ℂ := fun j t => ∑' n, (a n : ℂ) * χ.P ((t - lam n) / 2 ^ j) with hT
  have hTs : ∀ j t, Summable fun n => (a n : ℂ) * χ.P ((t - lam n) / 2 ^ j) := fun j t =>
    summable_mul_bdd ha fun n => hC _
  have hstep : ∀ j t, T j t - T (j + 1) t =
      d * (((2 : ℂ) ^ j)⁻¹ * χ.p (t / 2 ^ j) - ((2 : ℂ) ^ (j + 1))⁻¹ * χ.p (t / 2 ^ (j + 1))) +
        𝓕 (χ.EE q j) t := fun j t => by
    rw [← χ.step_identity hb hq ha hG j t, hT]
    dsimp only
    rw [← (hTs j t).tsum_sub (hTs (j + 1) t)]
    exact tsum_congr fun n => by ring
  have hsum : ∀ J t, T 0 t - T J t = d * (χ.p t - ((2 : ℂ) ^ J)⁻¹ * χ.p (t / 2 ^ J)) +
      ∑ j ∈ Finset.range J, 𝓕 (χ.EE q j) t := by
    intro J t
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ← sub_add_sub_cancel _ (T J t) _, ih, hstep]; ring
  have hT0 : ∀ t, Tendsto (fun J => T J t) atTop (𝓝 0) := by
    intro t
    have hlim : Tendsto (fun J => T J t) atTop (𝓝 (∑' n, (a n : ℂ) * χ.P 0)) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun n => |a n| * C)
        (ha.mul_right C) (fun n => ?_) (Eventually.of_forall fun J n => ?_)
      · refine Tendsto.const_mul _ ((χ.P_continuous.tendsto 0).comp ?_)
        exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    rwa [tsum_mul_right, ← Complex.ofReal_tsum, h0, Complex.ofReal_zero, zero_mul] at hlim
  obtain ⟨Cp, hCp, hp⟩ := χ.p_decay
  have hpb : ∀ t, ‖χ.p t‖ ≤ Cp := fun t => (hp t).trans (by
    have h1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
    have h2 : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
    have h3 : (1 + t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ ≤ 1 := by nlinarith
    nlinarith)
  have hp0 : ∀ t, Tendsto (fun J : ℕ => ((2 : ℂ) ^ J)⁻¹ * χ.p (t / 2 ^ J)) atTop (𝓝 0) := by
    intro t
    refine squeeze_zero_norm (a := fun J : ℕ => ((2 : ℝ) ^ J)⁻¹ * Cp) (fun J => ?_) ?_
    · rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
      gcongr; exact hpb _
    · simpa using ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).inv_tendsto_atTop).mul_const Cp
  -- limit of the remainder sums
  have hlim : ∀ t, Tendsto (fun J => ∑ j ∈ Finset.range J, 𝓕 (χ.EE q j) t) atTop
      (𝓝 (S t - d * χ.p t)) := by
    intro t
    have h1 := ((tendsto_const_nhds (x := T 0 t)).sub (hT0 t)).sub
      (((tendsto_const_nhds (x := χ.p t)).sub (hp0 t)).const_mul d)
    have e : T 0 t = S t := by simp [hT, hS]
    rw [sub_zero, sub_zero, e] at h1
    refine h1.congr fun J => ?_
    rw [← e, hsum J t]; ring
  have hEc : ∀ j, Continuous (𝓕 (χ.EE q j)) := fun j => continuous_fourier (χ.EE_integrable hb hq j)
  have hSm : AEStronglyMeasurable fun t => S t - d * χ.p t :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun J t => ∑ j ∈ Finset.range J, 𝓕 (χ.EE q j) t)
      (fun J => (continuous_finsetSum _ fun j _ => hEc j).aestronglyMeasurable)
      (Eventually.of_forall hlim)
  have hbs : Summable fun j => ∫ t, ‖𝓕 (χ.EE q j) t‖ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => (hE j).2) ?_
    exact ((hq.summable.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left
      K).mul_left 4
  have hrem : Integrable fun t => S t - d * χ.p t := by
    refine integrable_tsum_of (fun j => (hE j).1) hbs hSm (Eventually.of_forall fun t => ?_)
    refine le_of_tendsto (hlim t).enorm (Eventually.of_forall fun J => ?_)
    exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)
  have hSi : Integrable S := by
    have := hrem.add (χ.p_integrable.const_mul d)
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp
  -- the difference between the cumulative sum and its smoothing
  have hHb : ∀ x, ‖χ.H x‖ ≤ 1 + C := fun x => by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hC x))
    split_ifs <;> simp
  have hdiff : ∀ t, (cum a lam t : ℂ) - S t = ∑' n, (a n : ℂ) * χ.H (t - lam n) := by
    intro t
    have hs1 : Summable fun n => (a n : ℂ) * (if 0 ≤ t - lam n then 1 else 0) :=
      summable_mul_bdd (C := 1) ha fun n => by split_ifs <;> simp
    have hs2 : Summable fun n => (a n : ℂ) * χ.P (t - lam n) := summable_mul_bdd ha fun n => hC _
    have e : (cum a lam t : ℂ) = ∑' n, (a n : ℂ) * (if 0 ≤ t - lam n then 1 else 0) := by
      rw [cum, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      simp only [sub_nonneg]
      split_ifs <;> simp
    rw [e, hS]; dsimp only
    rw [← hs1.tsum_sub hs2]
    exact tsum_congr fun n => by unfold Cutoff.H; ring
  have hD : Integrable fun t => (cum a lam t : ℂ) - S t := by
    have hHi := χ.H_integrable hb
    refine integrable_tsum_of (F := fun n t => (a n : ℂ) * χ.H (t - lam n))
      (fun n => (hHi.comp_sub_right (lam n)).const_mul _) ?_
      ((Complex.measurable_ofReal.comp (measurable_cum ha lam)).aestronglyMeasurable.sub hSi.1)
      (Eventually.of_forall fun t => by rw [hdiff]; exact enorm_tsum_le_tsum_enorm)
    have e : ∀ n, ∫ t, ‖(a n : ℂ) * χ.H (t - lam n)‖ = |a n| * ∫ t, ‖χ.H t‖ := fun n => by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [integral_const_mul, integral_sub_right_eq_self (fun t => ‖χ.H t‖)]
    simp only [e]
    exact ha.mul_right _
  have hfin : Integrable fun t => (cum a lam t : ℂ) := by
    refine (hD.add hSi).congr (Eventually.of_forall fun t => ?_)
    simp
  simpa using hfin.re

end PereiraPloskerTrumping
