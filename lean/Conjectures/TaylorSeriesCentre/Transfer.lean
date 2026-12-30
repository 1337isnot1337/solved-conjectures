import Conjectures.TaylorSeriesCentre.WaveletLimit
import Conjectures.TaylorSeriesCentre.Lift
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Lemma 1: wave packets under a change of the centre

`wave F ζ N` is the packet `g_N` of the text and `circleNorm` the sum of the absolute values of
the Fourier coefficients on the unit circle. The main result is `circleNorm_wave_tendsto`.
-/

namespace TaylorSeriesCentre

open MeasureTheory Real FourierTransform SchwartzMap Filter Topology ComplexConjugate

noncomputable section

/-- The wave packet `g_N`. -/
def wave (F : ℝ → ℂ) (ζ : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ((√(N : ℝ) : ℝ) : ℂ)⁻¹ * ∑' n : ℤ, hat F ((n - N) / √(N : ℝ)) * conj ζ ^ n * z ^ n

/-- The `n`-th Fourier coefficient of `g` on the unit circle. -/
def circleCoeff (g : ℂ → ℂ) (n : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..2 * π,
    g (Complex.exp (Complex.I * s)) * Complex.exp (-(Complex.I * n * s))

/-- The norm `‖g‖_A` of a function on the unit circle. -/
def circleNorm (g : ℂ → ℂ) : ℝ := ∑' n : ℤ, ‖circleCoeff g n‖

/-! ### Periodization -/

lemma isBigO_of_decay {V : ℝ → ℂ} {C s₀ : ℝ}
    (hV : ∀ s, ‖V s‖ ≤ C * (1 + (s - s₀) ^ 2)⁻¹) :
    (fun x => V (2 * π * x)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hV s₀)
    simpa using this
  refine Asymptotics.IsBigO.of_bound (C * (3 + 2 * s₀ ^ 2)) ?_
  have : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 := by
    have := (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
    filter_upwards [this] with x hx using hx
  filter_upwards [this] with x hx
  rw [Real.rpow_neg (abs_nonneg x), Real.norm_of_nonneg (by positivity),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  refine (hV _).trans ?_
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hx2 : 0 < x ^ 2 := by positivity
  push_cast
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hx2]
  have hp : 1 ≤ 2 * π := by linarith [pi_gt_three]
  set y := 2 * π * x with hy
  have h1 : x ^ 2 ≤ y ^ 2 := by
    rw [hy, mul_pow]
    have : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ hp
    nlinarith
  have h2 : y ^ 2 ≤ 2 * (y - s₀) ^ 2 + 2 * s₀ ^ 2 := by nlinarith [sq_nonneg (y - 2 * s₀)]
  have h3 : 0 ≤ s₀ ^ 2 * (y - s₀) ^ 2 := by positivity
  nlinarith [sq_nonneg (y - s₀)]

/-- The Fourier coefficients of a periodization. -/
lemma coeff_periodize {V : ℝ → ℂ} (hc : Continuous V) {C s₀ : ℝ}
    (hV : ∀ s, ‖V s‖ ≤ C * (1 + (s - s₀) ^ 2)⁻¹) (m : ℤ) :
    (2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..2 * π,
      (∑' k : ℤ, V (s + 2 * π * k)) * Complex.exp (-(Complex.I * m * s)) = hat V m := by
  set f : C(ℝ, ℂ) := ⟨fun x => V (2 * π * x), by fun_prop⟩ with hf
  have hO := isBigO_of_decay hV
  have hsum : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(f.comp (ContinuousMap.addRight n)).restrict K‖ := fun K =>
    summable_of_isBigO (Real.summable_abs_int_rpow (one_lt_two))
      ((isBigO_norm_restrict_cocompact f two_pos hO K).comp_tendsto Int.tendsto_coe_cofinite)
  have h1 := Real.fourierCoeff_tsum_comp_add hsum m
  have h2 : 𝓕 (f : ℝ → ℂ) m = hat V m := by
    rw [hat_eq, Real.fourier_eq', Real.fourier_eq']
    have h3 := Measure.integral_comp_mul_left (fun v : ℝ =>
      Complex.exp (((-2 * π * inner ℝ v ((m : ℝ) / (2 * π)) : ℝ) : ℂ) * Complex.I) • V v) (2 * π)
    rw [abs_of_pos (by positivity)] at h3
    have h4 : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h4, ← Complex.real_smul, ← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf, ContinuousMap.coe_mk, RCLike.inner_apply, conj_trivial]
    congr 4
    field_simp
  rw [← h2, ← h1, fourierCoeff_eq_intervalIntegral _ _ 0]
  have h5 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun s : ℝ =>
    (∑' k : ℤ, V (s + 2 * π * k)) * Complex.exp (-(Complex.I * m * s)))
    (by positivity : 2 * π ≠ 0)
  rw [mul_zero, mul_one] at h5
  have h4 : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h4, ← Complex.real_smul, ← h5, one_div, inv_one, one_smul, zero_add]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hval : (Function.Periodic.lift (f.periodic_tsum_comp_add_zsmul 1)) (x : UnitAddCircle) =
      ∑' k : ℤ, V (2 * π * x + 2 * π * k) := by
    rw [Function.Periodic.lift_coe]
    have := (ContinuousMap.hasSum_apply (ContinuousMap.summable_of_locally_summable_norm hsum).hasSum x).tsum_eq
    simp only [zsmul_one]
    rw [← this]
    refine tsum_congr fun k => ?_
    simp [hf, mul_add]
  rw [hval, fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast; ring

/-- The scaling between the transported packet and its normal form. -/
lemma hat_transport (F : ℝ → ℂ) {h : ℝ} (hh : 0 < h) (p s₀ : ℝ) (ψ : ℝ → ℝ) (m : ℝ) :
    hat (fun s => Complex.exp (Complex.I * ((ψ (s - s₀) / h ^ 2 : ℝ) : ℂ)) * F (ψ (s - s₀) / h)) m =
      Complex.exp (Complex.I * ((-(m * s₀) : ℝ) : ℂ)) *
        ((h : ℂ) * hat (wavelet F h p ψ) (h * m - p / h)) := by
  have h1 := integral_sub_right_eq_self (μ := volume) (fun s : ℝ =>
    Complex.exp (Complex.I * ((ψ s / h ^ 2 : ℝ) : ℂ)) * F (ψ s / h) *
      Complex.exp (-(Complex.I * m * ((s + s₀ : ℝ) : ℂ)))) s₀
  have h2 := Measure.integral_comp_mul_left (fun s : ℝ =>
    Complex.exp (Complex.I * ((ψ s / h ^ 2 : ℝ) : ℂ)) * F (ψ s / h) *
      Complex.exp (-(Complex.I * m * ((s + s₀ : ℝ) : ℂ)))) h
  rw [abs_of_pos (inv_pos.2 hh)] at h2
  simp only [sub_add_cancel] at h1
  have h3 : ∫ s : ℝ, Complex.exp (Complex.I * ((ψ s / h ^ 2 : ℝ) : ℂ)) * F (ψ s / h) *
      Complex.exp (-(Complex.I * m * ((s + s₀ : ℝ) : ℂ))) =
      (h : ℂ) * (Complex.exp (Complex.I * ((-(m * s₀) : ℝ) : ℂ)) *
        ∫ σ : ℝ, wavelet F h p ψ σ *
          Complex.exp (-(Complex.I * ((h * m - p / h : ℝ) : ℂ) * σ))) := by
    have h4 : (h : ℂ) * ∫ σ : ℝ, Complex.exp (Complex.I * ((ψ (h * σ) / h ^ 2 : ℝ) : ℂ)) *
        F (ψ (h * σ) / h) * Complex.exp (-(Complex.I * m * ((h * σ + s₀ : ℝ) : ℂ))) =
        ∫ s : ℝ, Complex.exp (Complex.I * ((ψ s / h ^ 2 : ℝ) : ℂ)) * F (ψ s / h) *
          Complex.exp (-(Complex.I * m * ((s + s₀ : ℝ) : ℂ))) := by
      rw [h2, ← Complex.real_smul, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    rw [← h4, ← integral_const_mul (Complex.exp _)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    simp only [wavelet]
    have key : Complex.exp (Complex.I * ((ψ (h * σ) / h ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * m * ((h * σ + s₀ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((-(m * s₀) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (((ψ (h * σ) - p * (h * σ)) / h ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((h * m - p / h : ℝ) : ℂ) * σ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    linear_combination F (ψ (h * σ) / h) * key
  rw [hat, hat, h1, h3]
  ring

/-- Formula (1) of the text: Poisson summation. -/
lemma wave_eq_tsum (F : 𝓢(ℝ, ℂ)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    wave F ζ N (ζ * Complex.exp (Complex.I * t)) =
      ∑' k : ℤ, Complex.exp (Complex.I * ((N * (t + 2 * π * k) : ℝ) : ℂ)) *
        F (√(N : ℝ) * (t + 2 * π * k)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set h : ℝ := (√(N : ℝ))⁻¹ with hh
  have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hN))
  have hNh : (N : ℝ) = 1 / h ^ 2 := by
    rw [hh, inv_pow, one_div, inv_inv, Real.sq_sqrt hN0.le]
  have hsqh : √(N : ℝ) = 1 / h := by rw [hh]; simp
  obtain ⟨C, hC, hbd⟩ := wavelet_bounds F one_pos zero_le_one zero_le_one
  obtain ⟨-, b1, b2⟩ := hbd 1 id (fun _ => 1) (fun _ => 0) one_pos le_rfl
    (fun u => hasDerivAt_id u) (fun u => hasDerivAt_const u 1) rfl (fun _ => le_rfl)
    (fun _ => by simp) (fun _ => by simp)
  have hF1 : wavelet F 1 1 id = F := by ext σ; simp [wavelet]
  rw [hF1] at b1 b2
  set V : ℝ → ℂ := fun s => Complex.exp (Complex.I * ((id (s - 0) / h ^ 2 : ℝ) : ℂ)) *
    F (id (s - 0) / h) with hVdef
  have hVc : Continuous V := by
    have := F.continuous
    simp only [hVdef, id]
    fun_prop
  have hVb : ∀ s, ‖V s‖ ≤ C * (1 + (s - 0) ^ 2)⁻¹ := by
    intro s
    simp only [hVdef, id, sub_zero]
    rw [norm_mul, norm_phase, one_mul]
    refine (b1 _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine inv_anti₀ (by positivity) ?_
    have : s ^ 2 ≤ (s / h) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
      nlinarith [sq_nonneg s]
    linarith
  have hhatV : ∀ m : ℝ, hat V m = (h : ℂ) * hat F (h * m - 1 / h) := by
    intro m
    have e : wavelet F h 1 id = F := by
      ext σ
      simp only [wavelet, id, one_mul, sub_self, zero_div, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero]
      congr 1; field_simp
    rw [hVdef, hat_transport F hh0 1 0 id m, e]
    simp
  have hFf : ∀ n : ℤ, 𝓕 (fun x => V (2 * π * x)) n = (h : ℂ) * hat F (h * n - 1 / h) := by
    intro n
    rw [← hhatV, hat_eq, Real.fourier_eq', Real.fourier_eq']
    have h3 := Measure.integral_comp_mul_left (fun v : ℝ =>
      Complex.exp (((-2 * π * inner ℝ v ((n : ℝ) / (2 * π)) : ℝ) : ℂ) * Complex.I) • V v) (2 * π)
    rw [abs_of_pos (by positivity)] at h3
    have h4 : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h4, ← Complex.real_smul, ← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    congr 4
    field_simp
  have hS : Summable fun n : ℤ => 𝓕 (fun x => V (2 * π * x)) n := by
    simp_rw [hFf]
    refine Summable.of_norm_bounded ((summable_shift hh0 (1 / h)).mul_left (h * C)) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b2 _) hh0.le
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (f := fun x => V (2 * π * x)) (by fun_prop) one_lt_two (isBigO_of_decay hVb) hS (t / (2 * π))
  have hζc : conj ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
  rw [wave, ← tsum_mul_left]
  have hL : ∀ k : ℤ, Complex.exp (Complex.I * ((N * (t + 2 * π * k) : ℝ) : ℂ)) *
        F (√(N : ℝ) * (t + 2 * π * k)) = V (2 * π * (t / (2 * π) + k)) := by
    intro k
    have e : 2 * π * (t / (2 * π) + k) = t + 2 * π * k := by field_simp
    simp only [hVdef, id, sub_zero, e]
    rw [hsqh, hNh, one_div_mul_eq_div, one_div_mul_eq_div]
  simp_rw [hL]
  rw [hP]
  refine tsum_congr fun n => ?_
  rw [hFf, fourier_coe_apply, hsqh]
  have e1 : ((n : ℝ) - N) / (1 / h) = h * n - 1 / h := by rw [hNh]; field_simp
  have e2 : conj ζ ^ n * (ζ * Complex.exp (Complex.I * t)) ^ n =
      Complex.exp (2 * π * Complex.I * n * ((t / (2 * π) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) := by
    rw [← mul_zpow, ← mul_assoc, hζc, one_mul, ← Complex.exp_int_mul]
    congr 1
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    push_cast; field_simp
  rw [e1, mul_assoc (hat _ _), e2]
  push_cast
  rw [one_div, inv_inv]
  ring

/-! ### The packet after a change of the centre -/

/-- The change of variables near the point that is mapped to `ζ`. -/
def shift (α : ℝ) (w : ℂ) (u : ℝ) : ℝ := lift w (base α w + u) - lift w (base α w)

lemma hasDerivAt_shift {w : ℂ} (hw : w ∈ disc) (α u : ℝ) :
    HasDerivAt (shift α w) (lift' w (base α w + u)) u :=
  ((hasDerivAt_lift hw (base α w + u)).comp_const_add (base α w) u).sub_const _

lemma hasDerivAt_shift' {w : ℂ} (hw : w ∈ disc) (α u : ℝ) :
    HasDerivAt (fun u => lift' w (base α w + u)) (lift'' w (base α w + u)) u :=
  (hasDerivAt_lift' hw (base α w + u)).comp_const_add (base α w) u

lemma circleCoeff_wave (F : 𝓢(ℝ, ℂ)) (α : ℝ) {w : ℂ} (hw : w ∈ disc) {N : ℕ} (hN : 1 ≤ N)
    (m : ℤ) :
    ‖circleCoeff (fun z => wave F (Complex.exp (Complex.I * α)) N (mob w z)) m‖ =
      (√(N : ℝ))⁻¹ * ‖hat (wavelet F (√(N : ℝ))⁻¹ (lift' w (base α w + 0)) (shift α w))
        ((√(N : ℝ))⁻¹ * m - lift' w (base α w + 0) / (√(N : ℝ))⁻¹)‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set h : ℝ := (√(N : ℝ))⁻¹ with hh
  have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hN))
  have hNh : (N : ℝ) = 1 / h ^ 2 := by
    rw [hh, inv_pow, one_div, inv_inv, Real.sq_sqrt hN0.le]
  have hsqh : √(N : ℝ) = 1 / h := by rw [hh]; simp
  set s₀ := base α w
  have hr : ‖w‖ < 1 := hw
  have ha : 0 < (1 - ‖w‖ ^ 2) / 4 := by
    have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    linarith
  obtain ⟨C, hC, hbd⟩ := wavelet_bounds F (A1 := 1 / (1 - ‖w‖) ^ 2) (A2 := 2 / (1 - ‖w‖) ^ 4)
    ha (by positivity) (by positivity)
  obtain ⟨b0, b1, -⟩ := hbd h (shift α w) (fun u => lift' w (s₀ + u)) (fun u => lift'' w (s₀ + u))
    hh0 hh1 (hasDerivAt_shift hw α) (hasDerivAt_shift' hw α) (by simp [shift])
    (fun u => (lift'_bounds hr le_rfl _).1)
    (fun u => by
      have := lift'_bounds hr le_rfl (s₀ + u)
      exact abs_le.2 ⟨by linarith [this.1, this.2], this.2⟩)
    (fun u => lift''_bound hr le_rfl _)
  set V : ℝ → ℂ := fun s => Complex.exp (Complex.I * ((shift α w (s - s₀) / h ^ 2 : ℝ) : ℂ)) *
    F (shift α w (s - s₀) / h) with hVdef
  have hshift : Continuous (shift α w) :=
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_shift hw α u).continuousAt
  have hVc : Continuous V := by
    have := F.continuous
    simp only [hVdef]
    fun_prop
  have hVb : ∀ s, ‖V s‖ ≤ C * (1 + (s - s₀) ^ 2)⁻¹ := by
    intro s
    have h1 := b1 ((s - s₀) / h)
    have e : h * ((s - s₀) / h) = s - s₀ := by field_simp
    simp only [wavelet, e] at h1
    rw [norm_mul, norm_phase, one_mul] at h1
    simp only [hVdef]
    rw [norm_mul, norm_phase, one_mul]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine inv_anti₀ (by positivity) ?_
    have : (s - s₀) ^ 2 ≤ ((s - s₀) / h) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
      nlinarith [sq_nonneg (s - s₀)]
    linarith
  have hval : ∀ s : ℝ, wave F (Complex.exp (Complex.I * α)) N
      (mob w (Complex.exp (Complex.I * s))) = ∑' k : ℤ, V (s + 2 * π * k) := by
    intro s
    have e1 : mob w (Complex.exp (Complex.I * s)) = Complex.exp (Complex.I * α) *
        Complex.exp (Complex.I * ((shift α w (s - s₀) : ℝ) : ℂ)) := by
      rw [← exp_lift hw, ← exp_lift_base hw α, ← Complex.exp_add]
      congr 1
      rw [shift, add_sub_cancel]
      push_cast; ring
    rw [e1, wave_eq_tsum F (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α) hN]
    refine tsum_congr fun k => ?_
    have e2 : shift α w (s + 2 * π * k - s₀) = shift α w (s - s₀) + 2 * π * k := by
      rw [shift, shift, add_sub_cancel, add_sub_cancel, lift_add_two_pi]; ring
    simp only [hVdef, e2]
    rw [hsqh, hNh, one_div_mul_eq_div, one_div_mul_eq_div]
  rw [circleCoeff]
  simp only [hval]
  rw [coeff_periodize hVc hVb m, hVdef, hat_transport F hh0 (lift' w (s₀ + 0)) s₀ (shift α w) m,
    norm_mul, norm_phase, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]

/-- The coefficients of a packet after a change of the centre are absolutely summable. -/
theorem summable_circleCoeff_wave (F : 𝓢(ℝ, ℂ)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {w : ℂ} (hw : w ∈ disc)
    {N : ℕ} (hN : 1 ≤ N) :
    Summable fun m : ℤ => ‖circleCoeff (fun z => wave F ζ N (mob w z)) m‖ := by
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, ζ = Complex.exp (Complex.I * α) :=
    ⟨ζ.arg, by rw [mul_comm]; nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I ζ]; rw [hζ]; simp⟩
  simp_rw [circleCoeff_wave F α hw hN]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hh0 : 0 < (√(N : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hN0)
  have hh1 : (√(N : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hN))
  have hr : ‖w‖ < 1 := hw
  have ha : 0 < (1 - ‖w‖ ^ 2) / 4 := by
    have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    linarith
  obtain ⟨C, hC, hbd⟩ := wavelet_bounds F (A1 := 1 / (1 - ‖w‖) ^ 2) (A2 := 2 / (1 - ‖w‖) ^ 4)
    ha (by positivity) (by positivity)
  obtain ⟨-, -, b2⟩ := hbd _ (shift α w) (fun u => lift' w (base α w + u))
    (fun u => lift'' w (base α w + u))
    hh0 hh1 (hasDerivAt_shift hw α) (hasDerivAt_shift' hw α) (by simp [shift])
    (fun u => (lift'_bounds hr le_rfl _).1)
    (fun u => by
      have := lift'_bounds hr le_rfl (base α w + u)
      exact abs_le.2 ⟨by linarith [this.1, this.2], this.2⟩)
    (fun u => lift''_bound hr le_rfl _)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => b2 _)
    ((summable_shift hh0 _).mul_left C)).mul_left _

/-- Joint convergence in Lemma 1. -/
lemma circleNorm_wave_tendsto_joint (F : 𝓢(ℝ, ℂ)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {w₀ : ℂ}
    (hw₀ : w₀ ∈ disc) :
    Tendsto (fun x : ℕ × ℂ => circleNorm (fun z => wave F ζ x.1 (mob x.2 z))) (atTop ×ˢ 𝓝 w₀)
      (𝓝 (chirpNorm (chirpRate ζ w₀) F)) := by
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, ζ = Complex.exp (Complex.I * α) :=
    ⟨ζ.arg, by rw [mul_comm]; nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I ζ]; rw [hζ]; simp⟩
  obtain ⟨r, hr1, hr2⟩ := exists_between (mem_disc.1 hw₀)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr1.le
  have hrr : r ^ 2 < 1 := by nlinarith
  have hN1 : ∀ᶠ x : ℕ × ℂ in atTop ×ˢ 𝓝 w₀, 1 ≤ x.1 :=
    tendsto_fst.eventually (eventually_ge_atTop 1)
  have hwr : ∀ᶠ x : ℕ × ℂ in atTop ×ˢ 𝓝 w₀, ‖x.2‖ ≤ r :=
    tendsto_snd.eventually ((continuous_norm.continuousAt.eventually (gt_mem_nhds hr1)).mono
      fun _ h => le_of_lt h)
  have hpos : 0 < lift' w₀ (base α w₀) := by
    have := (lift'_bounds hr2 hr1.le (base α w₀)).1
    linarith
  have hmain := tendsto_wavelet_sum (l := atTop ×ˢ 𝓝 w₀) F
    (a := (1 - r ^ 2) / 4) (A1 := 1 / (1 - r) ^ 2) (A2 := 2 / (1 - r) ^ 4)
    (by linarith) (by positivity) (by positivity)
    (fun x : ℕ × ℂ => (√(x.1 : ℝ))⁻¹)
    (fun x => lift' x.2 (base α x.2 + 0) / (√(x.1 : ℝ))⁻¹)
    (fun x => shift α x.2) (fun x u => lift' x.2 (base α x.2 + u))
    (fun x u => lift'' x.2 (base α x.2 + u)) (p := lift' w₀ (base α w₀))
    (L := lift'' w₀ (base α w₀)) ?_ ?_ ?_ ?_
  · rw [lift''_base hw₀, integral_limitWavelet _ hpos] at hmain
    refine hmain.congr' ?_
    filter_upwards [hN1, hwr] with x hx1 hx2
    have hxd : x.2 ∈ disc := lt_of_le_of_lt hx2 hr2
    simp only [circleNorm, circleCoeff_wave F α hxd hx1]
    rw [tsum_mul_left]
  · filter_upwards [hN1, hwr] with x hx1 hx2
    have hxd : x.2 ∈ disc := lt_of_le_of_lt hx2 hr2
    have hN0 : (0 : ℝ) < x.1 := by exact_mod_cast hx1
    refine ⟨inv_pos.2 (Real.sqrt_pos.2 hN0),
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hx1)),
      hasDerivAt_shift hxd α, hasDerivAt_shift' hxd α, by simp [shift],
      fun u => (lift'_bounds hr2 hx2 _).1, fun u => ?_, fun u => lift''_bound hr2 hx2 _⟩
    have := lift'_bounds hr2 hx2 (base α x.2 + u)
    exact abs_le.2 ⟨by linarith [this.1, this.2], this.2⟩
  · have h1 : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact h1.comp tendsto_fst
  · have h1 : ContinuousAt (fun w : ℂ => (w, base α w + 0)) w₀ :=
      continuousAt_id.prodMk ((continuousAt_base hw₀ α).add continuousAt_const)
    have h2 : ContinuousAt (fun w : ℂ => lift' w (base α w + 0)) w₀ :=
      ContinuousAt.comp (f := fun w : ℂ => (w, base α w + 0))
        (g := fun x : ℂ × ℝ => lift' x.1 x.2) (continuousAt_lift' hw₀ _) h1
    have h3 := h2.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 w₀))
    simpa [Function.comp_def] using h3
  · intro ε hε
    have h1 := (Metric.continuousAt_iff.1 (continuousAt_lift'' hw₀ (base α w₀))) ε hε
    obtain ⟨δ, hδ, h2⟩ := h1
    refine ⟨δ / 2, by positivity, ?_⟩
    have h3 : ∀ᶠ w in 𝓝 w₀, dist w w₀ < δ := Metric.ball_mem_nhds _ hδ
    have h4 : ∀ᶠ w in 𝓝 w₀, dist (base α w) (base α w₀) < δ / 2 :=
      (continuousAt_base hw₀ α).eventually (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [tendsto_snd.eventually h3, tendsto_snd.eventually h4] with x hx1 hx2 v hv
    have := h2 (x := (x.2, base α x.2 + v)) (by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hx1, ?_⟩
      rw [Real.dist_eq] at hx2 ⊢
      have := abs_add_le (base α x.2 - base α w₀) v
      have e : base α x.2 + v - base α w₀ = base α x.2 - base α w₀ + v := by ring
      simp only [e]
      linarith)
    rw [Real.dist_eq] at this
    exact this.le

lemma tendstoUniformlyOn_of_joint {S : ℕ → ℂ → ℝ} {L : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ w ∈ K, Tendsto (fun x : ℕ × ℂ => S x.1 x.2) (atTop ×ˢ 𝓝 w) (𝓝 (L w))) :
    TendstoUniformlyOn S L atTop K := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 ?_
  refine Metric.tendstoLocallyUniformlyOn_iff.2 ?_
  intro ε hε w₀ hw₀
  have h1 := Metric.tendsto_nhds.1 (h w₀ hw₀) (ε / 3) (by positivity)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h1
  refine ⟨{w | pb w} ∩ K, inter_mem (mem_nhdsWithin_of_mem_nhds hb) self_mem_nhdsWithin, ?_⟩
  filter_upwards [ha] with N hN w hw
  have hp : Tendsto (fun N : ℕ => (N, w)) atTop (atTop ×ˢ 𝓝 w) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h2 : Tendsto (fun N : ℕ => S N w) atTop (𝓝 (L w)) := (h w hw.2).comp hp
  have h3 : dist (L w) (L w₀) ≤ ε / 3 :=
    le_of_tendsto (h2.dist tendsto_const_nhds) (ha.mono fun N hN => (hab hN hw.1).le)
  have h4 : dist (S N w) (L w₀) < ε / 3 := hab hN hw.1
  have h5 := dist_triangle_right (L w) (S N w) (L w₀)
  linarith

/-- **Lemma 1.** For a Schwartz function `F` and `ζ` on the unit circle, the norms of
`g_N ∘ φ_w` tend to `𝒩_c(F)` with `c = c_ζ(w)`, uniformly for `w` in a compact subset of the
disc. (The text assumes in addition that the transform of `F` has compact support.) -/
theorem circleNorm_wave_tendsto (F : 𝓢(ℝ, ℂ)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {K : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ disc) :
    TendstoUniformlyOn (fun (N : ℕ) (w : ℂ) => circleNorm (fun z => wave F ζ N (mob w z)))
      (fun w => chirpNorm (chirpRate ζ w) F) atTop K :=
  tendstoUniformlyOn_of_joint hK fun _ hw => circleNorm_wave_tendsto_joint F hζ (hKd hw)

end

end TaylorSeriesCentre
