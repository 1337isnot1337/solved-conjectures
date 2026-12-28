import Conjectures.GriffithsRestrictedSums.Limit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A positive alternating dyadic sum

Let `DD z = GG z - GG (2 * z)`. The numbers `DD (2 ^ d * x)`, `d` an integer, are nonnegative and
have sum one. Their alternating sum changes sign when `x` is doubled. It is not identically zero,
because a Mellin integral of `DD` at a nonzero imaginary point is nonzero. Hence the alternating
sum is positive for some `x`.
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology MeasureTheory ProbabilityTheory
open Set (Ioi Ioc)

/-! ### Averages of dilations -/

lemma norm_kernel {z : ℝ} (hz : 0 < z) (τ : ℝ) :
    ‖(z : ℂ) ^ ((τ : ℂ) * Complex.I - 1)‖ = z⁻¹ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hz]
  simp [Real.rpow_neg_one]

lemma dilate {κ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    ∫ z in Ioi (0 : ℝ), (κ (c * z) : ℂ) * (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1) =
      (c : ℂ) ^ (-((τ : ℂ) * Complex.I)) *
        ∫ z in Ioi (0 : ℝ), (κ z : ℂ) * (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1) := by
  have h := integral_comp_mul_left_Ioi
    (fun z : ℝ => (κ z : ℂ) * (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1)) 0 hc
  rw [mul_zero] at h
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 : ∀ z ∈ Ioi (0 : ℝ), (κ (c * z) : ℂ) * (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1) =
      (c : ℂ) ^ (-((τ : ℂ) * Complex.I) + 1) *
        ((κ (c * z) : ℂ) * ((c * z : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I - 1)) := by
    intro z hz
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le (le_of_lt hz)]
    have : (c : ℂ) ^ (-((τ : ℂ) * Complex.I) + 1) * (c : ℂ) ^ ((τ : ℂ) * Complex.I - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hc']; simp
    linear_combination -(κ (c * z) : ℂ) * (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1) * this
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, h, Complex.real_smul,
    Complex.cpow_add _ _ hc', Complex.cpow_one]
  push_cast
  field_simp

section avg

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {a b : α → ℝ} {κ : ℝ → ℝ}

lemma avg_integrable (ha : Measurable a) (ha0 : ∀ᵐ x ∂μ, 0 < a x) (hbm : Measurable b)
    (hb : Integrable b μ) (hκ : Measurable κ)
    (hi : IntegrableOn (fun z => κ z * z⁻¹) (Ioi 0)) (τ : ℝ) :
    Integrable (fun y : ℝ × α => ((b y.2 * κ (a y.2 * y.1) : ℝ) : ℂ) *
      (y.1 : ℂ) ^ ((τ : ℂ) * Complex.I - 1)) ((volume.restrict (Ioi 0)).prod μ) := by
  have hm : Measurable (fun y : ℝ × α => ((b y.2 * κ (a y.2 * y.1) : ℝ) : ℂ) *
      (y.1 : ℂ) ^ ((τ : ℂ) * Complex.I - 1)) := by
    refine (Complex.measurable_ofReal.comp ((hbm.comp measurable_snd).mul
      (hκ.comp ((ha.comp measurable_snd).mul measurable_fst)))).mul ?_
    exact (Complex.measurable_ofReal.comp measurable_fst).pow_const _
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  set J := ∫ z in Ioi (0 : ℝ), |κ z * z⁻¹|
  have hn : ∀ x, ∀ z ∈ Ioi (0 : ℝ), ‖((b x * κ (a x * z) : ℝ) : ℂ) *
      (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1)‖ = |b x| * |κ (a x * z)| * z⁻¹ := by
    intro x z hz
    rw [norm_mul, norm_kernel hz, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hs : ∀ x, 0 < a x → ∀ z ∈ Ioi (0 : ℝ), |κ (a x * z)| * z⁻¹ =
      a x * |κ (a x * z) * (a x * z)⁻¹| := by
    intro x hx z hz
    have hz' : 0 < z := hz
    rw [abs_mul, abs_of_pos (by positivity : 0 < (a x * z)⁻¹), mul_inv]
    field_simp
  have hint : ∀ x, 0 < a x → IntegrableOn (fun z => |κ (a x * z)| * z⁻¹) (Ioi 0) := by
    intro x hx
    have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun z => |κ z * z⁻¹|) 0 hx).2
      (by rw [mul_zero]; exact hi.abs)
    exact (h1.const_mul (a x)).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact (hs x hx z hz).symm)
  constructor
  · filter_upwards [ha0] with x hx
    refine ((hint x hx).const_mul |b x|).mono' (hm.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact ((hn x z hz).trans (mul_assoc _ _ _)).le
  · refine (hb.abs.mul_const J).congr ?_
    filter_upwards [ha0] with x hx
    rw [setIntegral_congr_fun measurableSet_Ioi (hn x)]
    simp only [mul_assoc]
    rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi (hs x hx), integral_const_mul,
      integral_comp_mul_left_Ioi (fun z => |κ z * z⁻¹|) 0 hx, mul_zero, smul_eq_mul,
      mul_inv_cancel_left₀ hx.ne']

lemma avg_inv (ha : Measurable a) (ha0 : ∀ᵐ x ∂μ, 0 < a x) (hbm : Measurable b)
    (hb : Integrable b μ) (hκ : Measurable κ)
    (hi : IntegrableOn (fun z => κ z * z⁻¹) (Ioi 0)) :
    IntegrableOn (fun z => (∫ x, b x * κ (a x * z) ∂μ) * z⁻¹) (Ioi 0) := by
  have h := (avg_integrable ha ha0 hbm hb hκ hi 0).integral_prod_left.re
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have : (z : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I - 1) = ((z⁻¹ : ℝ) : ℂ) := by
    simp [Complex.cpow_neg_one]
  simp only [this]
  rw [integral_mul_const, integral_complex_ofReal, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

lemma avg_mellin (ha : Measurable a) (ha0 : ∀ᵐ x ∂μ, 0 < a x) (hbm : Measurable b)
    (hb : Integrable b μ) (hκ : Measurable κ)
    (hi : IntegrableOn (fun z => κ z * z⁻¹) (Ioi 0)) (τ : ℝ) :
    ∫ z in Ioi (0 : ℝ), ((∫ x, b x * κ (a x * z) ∂μ : ℝ) : ℂ) *
        (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1) =
      (∫ x, (b x : ℂ) * (a x : ℂ) ^ (-((τ : ℂ) * Complex.I)) ∂μ) *
        ∫ z in Ioi (0 : ℝ), (κ z : ℂ) * (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1) := by
  have h := integral_integral_swap (f := fun (z : ℝ) (x : α) => ((b x * κ (a x * z) : ℝ) : ℂ) *
      (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1)) (avg_integrable ha ha0 hbm hb hκ hi τ)
  simp only [integral_mul_const, integral_complex_ofReal] at h
  rw [h, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ha0] with x hx
  push_cast
  simp only [mul_assoc]
  rw [integral_const_mul, dilate hx]

end avg

/-! ### The three averages -/

lemma expz_integrable : IntegrableOn (fun z : ℝ => (z * Real.exp (-z)) * z⁻¹) (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun z hz => ?_) measurableSet_Ioi
  have hz' : (0 : ℝ) < z := hz
  field_simp

lemma gamma_int (τ : ℝ) : ∫ z in Ioi (0 : ℝ), ((z * Real.exp (-z) : ℝ) : ℂ) *
    (z : ℂ) ^ ((τ : ℂ) * Complex.I - 1) = Complex.Gamma (1 + τ * Complex.I) := by
  rw [Complex.Gamma_eq_integral (by simp), Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hz : z ≠ 0)
  rw [Complex.cpow_sub _ _ hz', Complex.cpow_one,
    show 1 + (τ : ℂ) * Complex.I - 1 = τ * Complex.I by ring]
  push_cast
  field_simp

/-- Difference of two exponentials. -/
noncomputable def k₂ (z : ℝ) : ℝ := Real.exp (-z) - Real.exp (-(2 * z))

lemma k₂_eq (z : ℝ) : k₂ z = ∫ u in Ioc (1 : ℝ) 2, u⁻¹ * (u * z * Real.exp (-(u * z))) := by
  have h1 : ∀ u ∈ Ioc (1 : ℝ) 2, u⁻¹ * (u * z * Real.exp (-(u * z))) = z * Real.exp (-(u * z)) := by
    intro u hu
    have : (0 : ℝ) < u := by linarith [hu.1]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioc h1, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -Real.exp (-(u * z)))
    (fun u _ => by
      have h : HasDerivAt (fun u => -Real.exp (-(u * z))) (-(Real.exp (-(u * z)) * -(1 * z))) u :=
        ((((hasDerivAt_id u).mul_const z).neg).exp).neg
      exact h.congr_deriv (by ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold k₂; rw [one_mul]; ring

/-- Difference of two values of `G₀`. -/
noncomputable def k₁ (z : ℝ) : ℝ := G₀ z - G₀ (2 * z)

lemma k₁_eq (z : ℝ) : k₁ z = ∫ t in Ioc (0 : ℝ) 1, 1 * k₂ (t * z) := by
  unfold k₁ G₀ k₂
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_of_le zero_le_one]
  congr 1
  funext t
  rw [one_mul, mul_comm z t, mul_assoc 2 z t, mul_comm z t]

lemma G₀_continuous : Continuous G₀ := by
  unfold G₀
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

/-- The dyadic difference of the limit function. -/
noncomputable def DD (x : ℝ) : ℝ := GG x - GG (2 * x)

lemma Wz_continuous : Continuous Wz := by unfold Wz; fun_prop

lemma G₀_integrable {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun z => G₀ (x * Wz z)) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono' (G₀_comp_continuous hx).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (G₀_nonneg _)]
      exact G₀_le_one (mul_nonneg hx (Wz_pos z).le))

lemma DD_eq {x : ℝ} (hx : 0 ≤ x) : DD x = ∫ z, 1 * k₁ (Wz z * x) ∂(gaussianReal 0 1) := by
  unfold DD GG k₁
  rw [← integral_sub (G₀_integrable hx) (G₀_integrable (by positivity))]
  congr 1
  funext z
  rw [one_mul, mul_comm (Wz z), mul_assoc]

lemma k₂_inv : IntegrableOn (fun z => k₂ z * z⁻¹) (Ioi 0) := by
  have hb : Integrable (fun u : ℝ => u⁻¹) (volume.restrict (Ioc (1 : ℝ) 2)) := by
    refine (integrable_const (1 : ℝ)).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have : (0 : ℝ) < u := by linarith [hu.1]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hu.1.le
  simpa only [k₂_eq] using avg_inv (μ := volume.restrict (Ioc (1 : ℝ) 2)) (a := fun u => u)
    (b := fun u => u⁻¹) (κ := fun z => z * Real.exp (-z)) measurable_id
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        linarith [hu.1]) measurable_inv hb (by fun_prop) expz_integrable

lemma k₁_inv : IntegrableOn (fun z => k₁ z * z⁻¹) (Ioi 0) := by
  simpa only [k₁_eq] using avg_inv (μ := volume.restrict (Ioc (0 : ℝ) 1)) (a := fun u => u)
    (b := fun _ => 1) (κ := k₂) measurable_id
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact hu.1) measurable_const (integrable_const _) (by unfold k₂; fun_prop) k₂_inv

lemma k₁_measurable : Measurable k₁ := by
  have := G₀_continuous
  unfold k₁
  exact (this.sub (this.comp (continuous_const_mul 2))).measurable

lemma DD_inv : IntegrableOn (fun z => DD z * z⁻¹) (Ioi 0) := by
  refine (avg_inv (μ := gaussianReal 0 1) (a := Wz) (b := fun _ => 1) (κ := k₁)
    Wz_continuous.measurable (ae_of_all _ Wz_pos) measurable_const (integrable_const _)
    k₁_measurable k₁_inv).congr_fun (fun z hz => ?_) measurableSet_Ioi
  dsimp only
  rw [DD_eq (le_of_lt hz)]

/-! ### The nonzero Mellin value -/

/-- The frequency for which the kernel changes sign under doubling. -/
noncomputable def freq : ℝ := Real.pi / Real.log 2

lemma freq_pos : 0 < freq := div_pos Real.pi_pos (Real.log_pos (by norm_num))

lemma cpow_two_zpow (d : ℤ) : (((2 : ℝ) ^ d : ℝ) : ℂ) ^ ((freq : ℂ) * Complex.I) = (-1) ^ d := by
  have h2 : (((2 : ℝ) ^ d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (zpow_pos (by norm_num : (0 : ℝ) < 2) d).ne'
  rw [Complex.cpow_def_of_ne_zero h2, ← Complex.ofReal_log (by positivity), Real.log_zpow,
    ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  congr 1
  have h3 : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold freq
  push_cast at h3 ⊢
  field_simp

lemma mellin_k₂ : ∫ z in Ioi (0 : ℝ), (k₂ z : ℂ) * (z : ℂ) ^ ((freq : ℂ) * Complex.I - 1) ≠ 0 := by
  have hb : Integrable (fun u : ℝ => u⁻¹) (volume.restrict (Ioc (1 : ℝ) 2)) := by
    refine (integrable_const (1 : ℝ)).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have : (0 : ℝ) < u := by linarith [hu.1]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hu.1.le
  have h := avg_mellin (μ := volume.restrict (Ioc (1 : ℝ) 2)) (a := fun u => u)
    (b := fun u => u⁻¹) (κ := fun z => z * Real.exp (-z)) measurable_id
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        linarith [hu.1]) measurable_inv hb (by fun_prop) expz_integrable freq
  simp only [← k₂_eq] at h
  rw [h, gamma_int]
  have hf : (freq : ℂ) ≠ 0 := by exact_mod_cast freq_pos.ne'
  refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp))
  have h1 : ∀ u ∈ Ioc (1 : ℝ) 2, ((u⁻¹ : ℝ) : ℂ) * (u : ℂ) ^ (-((freq : ℂ) * Complex.I)) =
      (u : ℂ) ^ (-((freq : ℂ) * Complex.I) - 1) := by
    intro u hu
    have : (u : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [hu.1] : (0 : ℝ) < u).ne'
    rw [Complex.cpow_sub _ _ this, Complex.cpow_one, Complex.ofReal_inv]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc h1, ← intervalIntegral.integral_of_le (by norm_num),
    integral_cpow (Or.inr ⟨by simpa [sub_eq_add_neg] using hf, by
      rw [Set.uIcc_of_le (by norm_num)]; rintro ⟨h, _⟩; norm_num at h⟩), sub_add_cancel]
  have h2 := cpow_two_zpow 1
  rw [zpow_one, zpow_one] at h2
  rw [Complex.cpow_neg, h2]
  refine div_ne_zero ?_ (by simpa using hf)
  simp
  norm_num

lemma mellin_k₁ : ∫ z in Ioi (0 : ℝ), (k₁ z : ℂ) * (z : ℂ) ^ ((freq : ℂ) * Complex.I - 1) ≠ 0 := by
  have h := avg_mellin (μ := volume.restrict (Ioc (0 : ℝ) 1)) (a := fun u => u)
    (b := fun _ => 1) (κ := k₂) measurable_id
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact hu.1) measurable_const (integrable_const _) (by unfold k₂; fun_prop) k₂_inv freq
  simp only [← k₁_eq] at h
  rw [h]
  refine mul_ne_zero ?_ mellin_k₂
  simp only [Complex.ofReal_one, one_mul]
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl (by simp))]
  have h1 : -((freq : ℂ) * Complex.I) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [Complex.ofReal_zero, Complex.zero_cpow h1, Complex.ofReal_one, Complex.one_cpow, sub_zero]
  exact one_div_ne_zero h1

lemma mellin_DD : ∫ z in Ioi (0 : ℝ), (DD z : ℂ) * (z : ℂ) ^ ((freq : ℂ) * Complex.I - 1) ≠ 0 := by
  have h := avg_mellin (μ := gaussianReal 0 1) (a := Wz) (b := fun _ => 1) (κ := k₁)
    Wz_continuous.measurable (ae_of_all _ Wz_pos) measurable_const (integrable_const _)
    k₁_measurable k₁_inv freq
  have h1 : ∀ z ∈ Ioi (0 : ℝ), (DD z : ℂ) * (z : ℂ) ^ ((freq : ℂ) * Complex.I - 1) =
      ((∫ x, 1 * k₁ (Wz x * z) ∂(gaussianReal 0 1) : ℝ) : ℂ) *
        (z : ℂ) ^ ((freq : ℂ) * Complex.I - 1) := fun z hz => by rw [DD_eq (le_of_lt hz)]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, h]
  refine mul_ne_zero ?_ mellin_k₁
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  set c := √(2 / Real.pi)
  have hc : 0 < c := by positivity
  set β : ℂ := 1 / 2 - freq * Complex.I / 2
  have hβ : 0 < β.re := by simp [β]
  have h2 : ∀ z : ℝ, gaussianPDFReal 0 1 z • (((1 : ℝ) : ℂ) *
      (Wz z : ℂ) ^ (-((freq : ℂ) * Complex.I))) =
      ((√(2 * Real.pi))⁻¹ : ℝ) * (c : ℂ) ^ (-((freq : ℂ) * Complex.I)) *
        Complex.exp (-β * (z : ℂ) ^ 2) := by
    intro z
    have e1 : (Wz z : ℂ) ^ (-((freq : ℂ) * Complex.I)) = (c : ℂ) ^ (-((freq : ℂ) * Complex.I)) *
        Complex.exp (freq * Complex.I * (z : ℂ) ^ 2 / 2) := by
      unfold Wz
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le (Real.exp_pos _).le,
        Complex.cpow_def_of_ne_zero (x := ((Real.exp (-(z ^ 2 / 2)) : ℝ) : ℂ))
          (by exact_mod_cast (Real.exp_pos _).ne'), ← Complex.ofReal_log (Real.exp_pos _).le,
        Real.log_exp]
      congr 2; push_cast; ring
    rw [e1, Complex.real_smul, gaussianPDFReal]
    have e2 : Complex.exp (-β * (z : ℂ) ^ 2) = Complex.exp (-(z : ℂ) ^ 2 / 2) *
        Complex.exp (freq * Complex.I * (z : ℂ) ^ 2 / 2) := by
      rw [← Complex.exp_add]; congr 1; simp only [β]; ring
    rw [e2]
    push_cast
    simp only [sub_zero, mul_one, one_mul]
    ring
  simp only [h2]
  rw [integral_const_mul, integral_gaussian_complex hβ]
  have hβ0 : β ≠ 0 := by intro h; rw [h] at hβ; simp at hβ
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact_mod_cast (by positivity : 0 < (√(2 * Real.pi))⁻¹).ne'
  · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hc.ne')]; exact Complex.exp_ne_zero _
  · rw [Complex.cpow_def_of_ne_zero (div_ne_zero hpi hβ0)]; exact Complex.exp_ne_zero _

end GriffithsRestrictedSums
