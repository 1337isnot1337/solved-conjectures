import Conjectures.TaylorSeriesCentre.Stage
import Conjectures.TaylorSeriesCentre.Product
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# One stage of the construction for Theorem 2

The stage `h_j` has the constant amplitudes `L_j ζ_ε` with `L_j = 2^(-j/2)`. The parameters `s` and
`ω` are chosen such that the norm of `h_j` at the centre `0` is small, the coefficients of small
index are small for all centres in a compact set, the derivative has almost nonnegative real part,
and the norm is at least `1/2` for most centres.
-/

namespace TaylorSeriesCentre

open MeasureTheory ComplexConjugate Filter Topology
open scoped Real ENNReal

noncomputable section

/-- The amplitude `L_j = 2^(-j/2)`. -/
def amp (j : ℕ) : ℝ := (√2)⁻¹ ^ j

/-- The stage `h_j` with the parameters `s` and `ω`. -/
def hst (j : ℕ) (s ω : ℝ) (z : ℂ) : ℂ :=
  ∑ ε, stage (point ang j ε) (fun _ => amp j * point ang j ε) s ω z

/-- The coefficients of `h_j ∘ φ_a`. -/
def hcoeff (j : ℕ) (s ω : ℝ) (a : ℂ) (n : ℕ) : ℂ :=
  ∑ ε, scoeff a (point ang j ε) (fun _ => amp j * point ang j ε) s ω n

/-- Functions on the disc whose Taylor coefficients after a change of the centre decay
geometrically, uniformly for centres in a compact set. -/
def UT (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g disc ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ a : ℂ, ‖a‖ ≤ ρ → ∀ n, ‖tc (fun z => g (mob a z)) n‖ ≤ C * q ^ n

lemma amp_pos (j : ℕ) : 0 < amp j := by unfold amp; positivity

lemma tame_const (c : ℂ) : Tame fun _ => c :=
  ⟨‖c‖, norm_nonneg _, fun _ => le_rfl, fun t t' => by simp; positivity⟩

lemma norm_amp_mul (j : ℕ) (ε : Fin j → Bool) : ‖(amp j : ℂ) * point ang j ε‖ = amp j := by
  rw [norm_mul, norm_point, mul_one, Complex.norm_real, Real.norm_of_nonneg (amp_pos j).le]

lemma card_addr (j : ℕ) : (Fintype.card (Fin j → Bool) : ℝ) = 2 ^ j := by simp

section
variable {j : ℕ} {s ω : ℝ} {a : ℂ}

lemma tc_hst (hs : 0 ≤ s) (hω : 0 < ω) (ha : a ∈ disc) (n : ℕ) :
    tc (fun z => hst j s ω (mob a z)) n = hcoeff j s ω a n :=
  tc_stage Finset.univ ha (norm_point ang j) (fun _ => tame_const _) hs hω n

lemma differentiableOn_hst (hs : 0 ≤ s) (hω : 0 < ω) : DifferentiableOn ℂ (hst j s ω) disc := by
  rw [disc_eq]
  refine differentiableOn_of_hasSum one_pos (a := hcoeff j s ω 0) fun z hz => ?_
  rw [← disc_eq] at hz
  have : ∀ ε ∈ (Finset.univ : Finset (Fin j → Bool)), HasSum
      (fun n => scoeff 0 (point ang j ε) (fun _ => amp j * point ang j ε) s ω n * z ^ n)
      (stage (point ang j ε) (fun _ => amp j * point ang j ε) s ω z) := by
    intro ε _
    have := hasSum_scoeff zero_mem_disc (norm_point ang j ε)
      (tame_const (amp j * point ang j ε)) hs hω hz
    rwa [mob_zero_left] at this
  have h := hasSum_sum this
  simp only [hcoeff, Finset.sum_mul]
  exact h

/-! ### Bounds for the coefficients -/

lemma norm_kcoeff_zero_le {ζ : ℂ} (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖kcoeff a ζ x 0‖ ≤ x / (1 - ‖a‖) ^ 2 := by
  have hd : 0 < 1 - ‖a‖ := by have := mem_disc.1 ha; linarith
  have hd1 : 1 - ‖a‖ ≤ 1 := by linarith [norm_nonneg a]
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
  rw [kcoeff, norm_div, norm_mul, hζ, mul_one, hxn]
  have := kden_lower (a := a) hζ hx
  have : (1 - ‖a‖) ^ 2 ≤ ‖kden a ζ x‖ := by nlinarith
  gcongr

lemma norm_kcoeff_succ_le {ζ : ℂ} (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (n : ℕ) :
    ‖kcoeff a ζ x (n + 1)‖ ≤ x / (1 - ‖a‖) ^ 2 * (1 - (1 - ‖a‖ ^ 2) / 9 * x) ^ n := by
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
  rw [kcoeff, norm_mul, norm_mul, norm_pow, hxn, div_eq_mul_one_div]
  have := norm_kfac_le ha hζ hx
  have := norm_kratio_le ha hζ hx hx1
  gcongr

lemma norm_kcoeff_le_mul {ζ : ℂ} (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (n : ℕ) : ‖kcoeff a ζ x n‖ ≤ x / (1 - ‖a‖) ^ 2 := by
  cases n with
  | zero => exact norm_kcoeff_zero_le ha hζ hx
  | succ n =>
    refine (norm_kcoeff_succ_le ha hζ hx hx1 n).trans (mul_le_of_le_one_right (by positivity) ?_)
    have h1 := (norm_nonneg _).trans (norm_kratio_le ha hζ hx hx1)
    have := one_sub_sq_pos ha
    exact pow_le_one₀ h1 (by linarith [(by positivity : 0 ≤ (1 - ‖a‖ ^ 2) / 9 * x)])

lemma norm_scoeff_le {ζ c : ℂ} {B : ℝ} (hω : 0 < ω) (n : ℕ)
    (h : ∀ σ ∈ Set.Ioc s (s + 1 / ω), ‖kcoeff a ζ (Real.exp (-σ)) n‖ ≤ B) :
    ‖scoeff a ζ (fun _ => c) s ω n‖ ≤ ‖c‖ * B := by
  have h1 : ‖∫ σ in s..s + 1 / ω, c * kcoeff a ζ (Real.exp (-σ)) n‖ ≤
      ‖c‖ * B * |s + 1 / ω - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
    rw [Set.uIoc_of_le (le_add_inv hω)] at hσ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h σ hσ) (norm_nonneg _)
  rw [add_sub_cancel_left, abs_of_pos (by positivity)] at h1
  rw [scoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω.le]
  calc _ ≤ ω * (‖c‖ * B * (1 / ω)) := by gcongr
    _ = _ := by field_simp

lemma norm_hcoeff_le {B : ℝ} (hω : 0 < ω) (n : ℕ)
    (h : ∀ ε, ∀ σ ∈ Set.Ioc s (s + 1 / ω), ‖kcoeff a (point ang j ε) (Real.exp (-σ)) n‖ ≤ B) :
    ‖hcoeff j s ω a n‖ ≤ 2 ^ j * amp j * B := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _ε : Fin j → Bool, amp j * B := by
        refine Finset.sum_le_sum fun ε _ => ?_
        have := norm_scoeff_le (c := amp j * point ang j ε) hω n (h ε)
        rwa [norm_amp_mul] at this
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_addr]; ring

/-- The coefficients of small index. -/
lemma norm_hcoeff_low {ρ : ℝ} (hρ : ρ < 1) (hs : 0 ≤ s) (hω : 0 < ω) (ha : ‖a‖ ≤ ρ) (n : ℕ) :
    ‖hcoeff j s ω a n‖ ≤ 2 ^ j * amp j / (1 - ρ) ^ 2 * Real.exp (-s) := by
  have had : a ∈ disc := lt_of_le_of_lt ha hρ
  have h := norm_hcoeff_le (j := j) (s := s) (a := a) (B := Real.exp (-s) / (1 - ρ) ^ 2) hω n
    fun ε σ hσ => ?_
  · refine h.trans (le_of_eq ?_); ring
  · refine (norm_kcoeff_le_mul had (norm_point ang j ε) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith [hσ.1])) n).trans ?_
    have h1 : Real.exp (-σ) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith [hσ.1])
    have h2 : 0 < 1 - ρ := by linarith
    gcongr

lemma ut_hst (hs : 0 ≤ s) (hω : 0 < ω) : UT (hst j s ω) := by
  refine ⟨differentiableOn_hst hs hω, fun ρ hρ0 hρ => ?_⟩
  set x := Real.exp (-(s + 1 / ω)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hS : 0 ≤ s + 1 / ω := by positivity
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set q := 1 - (1 - ρ ^ 2) / 9 * x with hq
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hq1 : q < 1 := by rw [hq]; linarith [(by positivity : 0 < (1 - ρ ^ 2) / 9 * x)]
  have hq0 : 0 < q := by rw [hq]; nlinarith [sq_nonneg ρ]
  have hd : 0 < 1 - ρ := by linarith
  have hA := amp_pos j
  refine ⟨2 ^ j * amp j * (1 / ((1 - ρ) ^ 2 * q)), q, by positivity, hq0.le, hq1, fun a ha n => ?_⟩
  have had : a ∈ disc := lt_of_le_of_lt ha hρ
  rw [tc_hst hs hω had, mul_assoc]
  refine norm_hcoeff_le hω n fun ε σ hσ => ?_
  have hσ0 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hσ.1])
  have hσx : x ≤ Real.exp (-σ) := Real.exp_le_exp.2 (by linarith [hσ.2])
  have hd' : 1 - ρ ≤ 1 - ‖a‖ := by linarith
  have hden : Real.exp (-σ) / (1 - ‖a‖) ^ 2 ≤ 1 / (1 - ρ) ^ 2 := by gcongr
  cases n with
  | zero =>
    refine (norm_kcoeff_zero_le had (norm_point ang j ε) (Real.exp_pos _).le).trans
      (hden.trans ?_)
    rw [pow_zero, mul_one]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_right (by positivity) hq1.le)
  | succ n =>
    refine (norm_kcoeff_succ_le had (norm_point ang j ε) (Real.exp_pos _).le hσ0 n).trans ?_
    have h1 : 1 - (1 - ‖a‖ ^ 2) / 9 * Real.exp (-σ) ≤ q := by
      have h2 : (1 - ρ ^ 2) ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have : (1 - ρ ^ 2) / 9 * x ≤ (1 - ‖a‖ ^ 2) / 9 * Real.exp (-σ) := by
        refine mul_le_mul (by linarith) hσx hx0.le ?_
        linarith
      rw [hq]; linarith
    have h0 : 0 ≤ 1 - (1 - ‖a‖ ^ 2) / 9 * Real.exp (-σ) :=
      (norm_nonneg _).trans (norm_kratio_le had (norm_point ang j ε) (Real.exp_pos _).le hσ0)
    calc _ ≤ 1 / (1 - ρ) ^ 2 * q ^ n := by gcongr
      _ = _ := by rw [pow_succ]; field_simp; ring

/-! ### The norm at the centre `0` -/

lemma kcoeff_zero_centre {ζ : ℂ} (hζ : ‖ζ‖ = 1) (σ : ℝ) (n : ℕ) :
    kcoeff 0 ζ (Real.exp (-σ)) n = weight 1 n σ * conj ζ ^ n := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hc := conj_mul_self hζ
  have hc' : conj ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_right hc
  have hx : (1 + (Real.exp (-σ) : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : 1 + Real.exp (-σ) ≠ 0)
  rw [hc', weight, one_mul]
  cases n with
  | zero =>
    simp only [kcoeff, kden]; push_cast
    push_cast at hx
    field_simp
    simp
  | succ n =>
    simp only [kcoeff, kden, kfac, kratio]; push_cast
    push_cast at hx
    simp only [map_zero, zero_mul, add_zero, norm_zero, Complex.ofReal_zero]
    rw [one_div, mul_inv, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow]
    field_simp
    ring

lemma hcoeff_zero (n : ℕ) : hcoeff j s ω 0 n = ((amp j * (∏ l : Fin j,
      2 * Real.cos (((n : ℝ) - 1) * ang l)) * (ω * ∫ σ in s..s + 1 / ω, weight 1 n σ) : ℝ) : ℂ) := by
  have h1 : ∀ ε, scoeff 0 (point ang j ε) (fun _ => amp j * point ang j ε) s ω n =
      amp j * (point ang j ε * conj (point ang j ε) ^ n) *
        (ω * ((∫ σ in s..s + 1 / ω, weight 1 n σ : ℝ) : ℂ)) := by
    intro ε
    rw [scoeff, ← intervalIntegral.integral_ofReal]
    simp only [kcoeff_zero_centre (norm_point ang j ε)]
    have : ∀ σ : ℝ, (amp j : ℂ) * point ang j ε * (weight 1 n σ * conj (point ang j ε) ^ n) =
        (amp j * (point ang j ε * conj (point ang j ε) ^ n)) * weight 1 n σ := fun σ => by ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hcoeff]
  simp only [h1]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_point]
  push_cast; ring

/-- The norm of the stage at the centre `0`. -/
lemma sum_hcoeff_zero_le (j : ℕ) : ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → ∀ ω, 0 < ω → ∀ N,
    ∑ n ∈ Finset.range N, ‖hcoeff j s ω 0 n‖ ≤ 2 * (1.36 / √2) ^ j := by
  obtain ⟨D, hD, h⟩ := sum_weight_prod_le j
  have hA := amp_pos j
  refine ⟨D, fun s hs ω hω N => ?_⟩
  have hc : ∀ n, Continuous (weight 1 n) := continuous_weight one_pos
  have h1 : ∀ n ∈ Finset.range N, ‖hcoeff j s ω 0 n‖ = amp j * ω * ∫ σ in s..s + 1 / ω,
      weight 1 n σ * |∏ l : Fin j, 2 * Real.cos (((n : ℝ) - 1) * ang l)| := by
    intro n _
    have h2 : 0 ≤ ∫ σ in s..s + 1 / ω, weight 1 n σ :=
      intervalIntegral.integral_nonneg (le_add_inv hω) fun σ _ => weight_nonneg one_pos n σ
    rw [hcoeff_zero, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hA,
      abs_of_nonneg (mul_nonneg hω.le h2), intervalIntegral.integral_mul_const]
    ring
  have hci : ∀ n : ℕ, Continuous fun σ => weight 1 n σ *
      |∏ l : Fin j, 2 * Real.cos (((n : ℝ) - 1) * ang l)| := fun n =>
    (hc n).mul continuous_const
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun n _ =>
    (hci n).intervalIntegrable _ _]
  have h3 : ∫ σ in s..s + 1 / ω, ∑ n ∈ Finset.range N,
      weight 1 n σ * |∏ l : Fin j, 2 * Real.cos (((n : ℝ) - 1) * ang l)| ≤
      ∫ _σ in s..s + 1 / ω, 2 * 1.36 ^ j := by
    refine intervalIntegral.integral_mono_on (le_add_inv hω)
      ((continuous_finsetSum _ fun n _ => hci n).intervalIntegrable _ _)
      (by simp) fun σ hσ => (h σ N).trans ?_
    have h4 : D * Real.exp (-σ) ≤ 1 := by
      have h5 : D ≤ Real.exp σ := by linarith [Real.add_one_le_exp σ, hσ.1]
      calc _ ≤ Real.exp σ * Real.exp (-σ) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    have h6 : (1 : ℝ) ≤ 1.36 ^ j := one_le_pow₀ (by norm_num)
    linarith
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h3
  calc _ ≤ amp j * ω * (1 / ω * (2 * 1.36 ^ j)) := by gcongr
    _ = _ := by rw [amp, div_pow, inv_pow]; field_simp

/-! ### The derivative -/

lemma kernel_den {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : z ∈ disc) :
    0 < (1 - z * conj ζ).re := by
  have h1 : ‖z * conj ζ‖ < 1 := by rw [norm_mul, Complex.norm_conj, hζ, mul_one]; exact hz
  have h2 := Complex.re_le_norm (z * conj ζ)
  rw [Complex.sub_re, Complex.one_re]; linarith

lemma one_le_kernel_den {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : z ∈ disc) (σ : ℝ) :
    1 ≤ ‖1 + (Real.exp σ : ℂ) * (1 - z * conj ζ)‖ := by
  have h1 := kernel_den hζ hz
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  linarith [mul_pos (Real.exp_pos σ) h1]

lemma hasDerivAt_stage {ζ c z : ℂ} (hζ : ‖ζ‖ = 1) (hz : z ∈ disc) (s : ℝ) (hω : 0 < ω) :
    HasDerivAt (stage ζ (fun _ => c) s ω) (ω * (c * conj ζ * ∫ σ in s..s + 1 / ω,
      (Real.exp σ : ℂ) / (1 + Real.exp σ * (1 - z * conj ζ)) ^ 2)) z := by
  have hne : ∀ z ∈ disc, ∀ σ : ℝ, 1 + (Real.exp σ : ℂ) * (1 - z * conj ζ) ≠ 0 := by
    intro z hz σ h
    have := one_le_kernel_den hζ hz σ
    rw [h, norm_zero] at this; linarith
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := s) (b := s + 1 / ω) (s := disc) (x₀ := z)
    (F := fun z σ => c / (1 + (Real.exp σ : ℂ) * (1 - z * conj ζ)))
    (F' := fun z σ => c * conj ζ * ((Real.exp σ : ℂ) / (1 + Real.exp σ * (1 - z * conj ζ)) ^ 2))
    (bound := fun _ => ‖c‖ * Real.exp (s + 1 / ω)) (isOpen_disc.mem_nhds hz) ?_ ?_ ?_ ?_
    (by simp) ?_).2
  · have h2 := h.const_mul (ω : ℂ)
    rw [intervalIntegral.integral_const_mul] at h2
    exact h2
  · filter_upwards [isOpen_disc.mem_nhds hz] with y hy
    exact (Continuous.div continuous_const (by fun_prop) (hne y hy)).aestronglyMeasurable
  · exact (Continuous.div continuous_const (by fun_prop) (hne z hz)).intervalIntegrable _ _
  · exact (Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop)
      fun σ => pow_ne_zero 2 (hne z hz σ))).aestronglyMeasurable
  · refine Eventually.of_forall fun σ hσ y hy => ?_
    rw [Set.uIoc_of_le (le_add_inv hω)] at hσ
    rw [norm_mul, norm_mul, Complex.norm_conj, hζ, mul_one, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos σ).le]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : 1 ≤ ‖1 + (Real.exp σ : ℂ) * (1 - y * conj ζ)‖ ^ 2 :=
      one_le_pow₀ (one_le_kernel_den hζ hy σ)
    exact (div_le_self (Real.exp_pos σ).le h1).trans (Real.exp_le_exp.2 hσ.2)
  · refine Eventually.of_forall fun σ _ y hy => ?_
    have h1 : HasDerivAt (fun y : ℂ => 1 + (Real.exp σ : ℂ) * (1 - y * conj ζ))
        ((Real.exp σ : ℂ) * (-(1 * conj ζ))) y :=
      ((((hasDerivAt_id y).mul_const (conj ζ)).const_sub 1).const_mul _).const_add 1
    convert (hasDerivAt_const y c).fun_div h1 (hne y hy σ) using 1
    ring

/-- The derivative of a stage has almost nonnegative real part. -/
lemma re_deriv_stage {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : z ∈ disc) {L : ℝ} (hL : 0 ≤ L) (s : ℝ)
    (hω : 0 < ω) : ∃ d : ℂ, HasDerivAt (stage ζ (fun _ => L * ζ) s ω) d z ∧
      -(ω * L * Real.exp s) ≤ d.re := by
  refine ⟨_, hasDerivAt_stage hζ hz s hω, ?_⟩
  set y := 1 - z * conj ζ with hy
  have hre : 0 < y.re := kernel_den hζ hz
  have hne : ∀ σ : ℝ, 1 + (Real.exp σ : ℂ) * y ≠ 0 := by
    intro σ h
    have := one_le_kernel_den hζ hz σ
    rw [h, norm_zero] at this; linarith
  have hd : ∀ σ ∈ Set.uIcc s (s + 1 / ω), HasDerivAt
      (fun σ : ℝ => (Real.exp σ : ℂ) / (1 + Real.exp σ * y))
      ((Real.exp σ : ℂ) / (1 + Real.exp σ * y) ^ 2) σ := by
    intro σ _
    have h1 : HasDerivAt (fun σ : ℝ => (Real.exp σ : ℂ)) (Real.exp σ : ℂ) σ :=
      (Real.hasDerivAt_exp σ).ofReal_comp
    convert h1.fun_div ((h1.mul_const y).const_add 1) (hne σ) using 1
    ring
  have hc : Continuous fun σ : ℝ => (Real.exp σ : ℂ) / (1 + Real.exp σ * y) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun σ => pow_ne_zero 2 (hne σ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have e : (ω : ℂ) * (L * ζ * conj ζ * ((Real.exp (s + 1 / ω) : ℂ) /
      (1 + Real.exp (s + 1 / ω) * y) - (Real.exp s : ℂ) / (1 + Real.exp s * y))) =
      ((ω * L : ℝ) : ℂ) * ((Real.exp (s + 1 / ω) : ℂ) / (1 + Real.exp (s + 1 / ω) * y) -
        (Real.exp s : ℂ) / (1 + Real.exp s * y)) := by
    push_cast
    linear_combination (ω * L * ((Complex.exp (s + 1 / ω) : ℂ) /
      (1 + Complex.exp (s + 1 / ω) * y) - (Complex.exp s : ℂ) / (1 + Complex.exp s * y))) *
        conj_mul_self hζ
  rw [e, Complex.re_ofReal_mul, Complex.sub_re]
  have h1 : 0 ≤ ((Real.exp (s + 1 / ω) : ℂ) / (1 + Real.exp (s + 1 / ω) * y)).re := by
    rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, Complex.add_re, Complex.one_re,
      Complex.re_ofReal_mul]
    have := Complex.normSq_nonneg (1 + (Real.exp (s + 1 / ω) : ℂ) * y)
    positivity
  have h2 : ((Real.exp s : ℂ) / (1 + Real.exp s * y)).re ≤ Real.exp s := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
    exact div_le_self (Real.exp_pos s).le (one_le_kernel_den hζ hz s)
  have h3 : 0 ≤ ω * L := by positivity
  nlinarith [mul_nonneg h3 h1, mul_le_mul_of_nonneg_left h2 h3]

lemma re_deriv_hst {z : ℂ} (hz : z ∈ disc) (j : ℕ) (s : ℝ) (hω : 0 < ω) :
    -(2 ^ j * amp j * Real.exp s * ω) ≤ (deriv (hst j s ω) z).re := by
  choose d hd1 hd2 using fun ε : Fin j → Bool =>
    re_deriv_stage (norm_point ang j ε) hz (amp_pos j).le s hω
  have h : HasDerivAt (hst j s ω) (∑ ε, d ε) z := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun ε _ => hd1 ε
    exact this
  rw [h.deriv, Complex.re_sum]
  calc _ = ∑ _ε : Fin j → Bool, -(ω * amp j * Real.exp s) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_addr]; ring
    _ ≤ _ := Finset.sum_le_sum fun ε _ => hd2 ε

/-! ### The exceptional centres -/

lemma measurable_hcoeff (j : ℕ) (s ω : ℝ) (n : ℕ) : Measurable fun a => hcoeff j s ω a n := by
  refine Finset.measurable_fun_sum _ fun ε _ => ?_
  have h : StronglyMeasurable (fun p : ℂ × ℝ => (amp j : ℂ) * point ang j ε *
      kcoeff p.1 (point ang j ε) (Real.exp (-p.2)) n) := by
    refine Measurable.stronglyMeasurable ?_
    cases n with
    | zero => simp only [kcoeff, kden]; fun_prop
    | succ n => simp only [kcoeff, kfac, kratio, kden]; fun_prop
  simp only [scoeff, intervalIntegral]
  exact ((h.integral_prod_right' (ν := volume.restrict _)).measurable.sub
    (h.integral_prod_right' (ν := volume.restrict _)).measurable).const_mul _

lemma amp_ge (j : ℕ) : 0.8 * (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ amp j := by
  have e : amp j = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    rw [amp, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

lemma exists_small_bad (j : ℕ) {s : ℝ} (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, volume {a | a ∈ disc ∧ taylorNorm
      (fun z => hst j s (1 / ((k : ℝ) + 1)) (mob a z)) < ENNReal.ofReal (1 / 2)} ≤
        ENNReal.ofReal δ := by
  obtain ⟨Z, -, hZ, hres⟩ := exists_null_set (point_ang_injective j)
  have hωk : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  set F : ℕ → ℂ → ℝ≥0∞ := fun k a => ∑' n, ‖hcoeff j s (1 / ((k : ℝ) + 1)) a n‖ₑ with hF
  have hFm : ∀ k, Measurable (F k) := fun k =>
    Measurable.tsum fun n => (measurable_hcoeff j s _ n).enorm
  have hFt : ∀ k : ℕ, ∀ a ∈ disc,
      taylorNorm (fun z => hst j s (1 / ((k : ℝ) + 1)) (mob a z)) = F k a := by
    intro k a ha
    simp only [taylorNorm, hF, tc_hst hs (hωk k) ha]
  set B : ℕ → Set ℂ := fun m => {a | a ∈ disc ∧ ∃ k, m ≤ k ∧ F k a < ENNReal.ofReal (1 / 2)}
    with hB
  have hBm : ∀ m, MeasurableSet (B m) := by
    intro m
    have : B m = disc ∩ ⋃ k, ⋃ (_ : m ≤ k), {a | F k a < ENNReal.ofReal (1 / 2)} := by
      ext a; simp [hB]
    rw [this]
    exact isOpen_disc.measurableSet.inter (MeasurableSet.iUnion fun k => MeasurableSet.iUnion
      fun _ => measurableSet_lt (hFm k) measurable_const)
  have hBa : Antitone B := fun m m' h a ha =>
    ⟨ha.1, ha.2.imp fun k hk => ⟨h.trans hk.1, hk.2⟩⟩
  have hB0 : volume (⋂ m, B m) = 0 := by
    refine measure_mono_null (fun a ha => ?_) hZ
    by_contra haZ
    have had : a ∈ disc := (Set.mem_iInter.1 ha 0).1
    have hA := amp_pos j
    have h4 := liminf_stage_ge (a := a) (lam := ang) (j := j) had (hres a ⟨had, haZ⟩)
      (v := fun ε _ => amp j * point ang j ε) (K := fun _ => 0)
      (fun ε => (LipschitzWith.const _).lipschitzOnWith) (amp_ge j)
      (fun ε t _ => by rw [norm_amp_mul]; linarith) (fun ε t _ => by rw [norm_amp_mul]; linarith) hs
    have h5 : ENNReal.ofReal (1 / 2) < ENNReal.ofReal 0.55 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    have h6 := eventually_lt_of_lt_liminf (h5.trans_le h4)
    have h7 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall hωk⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h7.eventually h6)
    obtain ⟨-, k, hk1, hk2⟩ := Set.mem_iInter.1 ha m
    have h8 := hm k hk1
    rw [← hFt k a had] at hk2
    exact absurd h8 (not_lt.2 hk2.le)
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (fun m => (hBm m).nullMeasurableSet) hBa
    ⟨0, ((measure_mono (fun a ha => ha.1 : B 0 ⊆ disc)).trans_lt (by
      rw [disc_eq]; exact measure_ball_lt_top)).ne⟩
  rw [hB0] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with k hk
  refine (measure_mono fun a ha => ?_).trans hk.le
  exact ⟨ha.1, k, le_rfl, by rw [← hFt k a ha.1]; exact ha.2⟩

/-! ### The choice of the parameters -/

lemma sum_Ico_geometric_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (M N : ℕ) :
    ∑ n ∈ Finset.Ico M N, q ^ n ≤ q ^ M * (1 / (1 - q)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [pow_add]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_geometric_le h0 h1 _) (by positivity)

/-- One step of the construction for Theorem 2: the conditions (a), (b) and (c) of the text,
together with the bounds for the norm and for the derivative of the new stage. -/
theorem exists_step (j : ℕ) {g : ℂ → ℂ} (hg : UT g) (M₀ : ℕ) :
    ∃ (M : ℕ) (h : ℂ → ℂ), M₀ ≤ M ∧ UT h ∧
      (∀ a : ℂ, ‖a‖ ≤ 1 - 1 / ((j : ℝ) + 1) → ∀ N,
        ∑ n ∈ Finset.Ico M N, ‖tc (fun z => g (mob a z)) n‖ ≤ (1 / 2) ^ j) ∧
      (∀ a : ℂ, ‖a‖ ≤ 1 - 1 / ((j : ℝ) + 1) →
        ∑ n ∈ Finset.range M, ‖tc (fun z => h (mob a z)) n‖ ≤ (1 / 2) ^ j) ∧
      volume {a | a ∈ disc ∧ taylorNorm (fun z => h (mob a z)) < ENNReal.ofReal (1 / 2)} ≤
        ENNReal.ofReal ((1 / 2) ^ j) ∧
      (∀ N, ∑ n ∈ Finset.range N, ‖tc h n‖ ≤ 2 * (1.36 / √2) ^ j) ∧
      ∀ z ∈ disc, -((1 / 2) ^ j / 4) ≤ (deriv h z).re := by
  set ρ := 1 - 1 / ((j : ℝ) + 1) with hρdef
  have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hρ0 : 0 ≤ ρ := by
    rw [hρdef, sub_nonneg, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hhalf : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hA := amp_pos j
  -- the choice of `M`
  obtain ⟨C, q, hC, hq0, hq1, hCq⟩ := hg.2 ρ hρ0 hρ1
  have hMlim : Tendsto (fun M : ℕ => C * (q ^ M * (1 / (1 - q)))) atTop (𝓝 (C * (0 * (1 / (1 - q))))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _).const_mul _
  rw [zero_mul, mul_zero] at hMlim
  obtain ⟨M, hM1, hM2⟩ := ((hMlim.eventually (gt_mem_nhds hhalf)).and
    (eventually_ge_atTop M₀)).exists
  -- the choice of `s`
  obtain ⟨s₀, hs₀⟩ := sum_hcoeff_zero_le j
  set Q := 2 ^ j * amp j / (1 - ρ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hslim : Tendsto (fun s : ℝ => M * (Q * Real.exp (-s))) atTop (𝓝 (M * (Q * 0))) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul _).const_mul _
  rw [mul_zero, mul_zero] at hslim
  obtain ⟨s, hs1, hs2, hs3⟩ := ((hslim.eventually (gt_mem_nhds hhalf)).and
    ((eventually_ge_atTop s₀).and (eventually_ge_atTop 0))).exists
  -- the choice of `ω`
  have hωlim : Tendsto (fun k : ℕ => 2 ^ j * amp j * Real.exp s * (1 / ((k : ℝ) + 1))) atTop
      (𝓝 (2 ^ j * amp j * Real.exp s * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
  rw [mul_zero] at hωlim
  obtain ⟨k, hk1, hk2⟩ := ((hωlim.eventually (gt_mem_nhds (by positivity : 0 < (1 / 2 : ℝ) ^ j / 4))).and
    (exists_small_bad j hs3 hhalf)).exists
  set ω := 1 / ((k : ℝ) + 1) with hωdef
  have hω : 0 < ω := by positivity
  refine ⟨M, hst j s ω, hM2, ut_hst hs3 hω, fun a ha N => ?_, fun a ha => ?_, hk2, fun N => ?_,
    fun z hz => ?_⟩
  · refine (Finset.sum_le_sum fun n _ => hCq a ha n).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_Ico_geometric_le hq0 hq1 M N) hC).trans hM1.le
  · have had : a ∈ disc := lt_of_le_of_lt ha hρ1
    calc _ ≤ ∑ _n ∈ Finset.range M, Q * Real.exp (-s) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [tc_hst hs3 hω had]
          exact norm_hcoeff_low hρ1 hs3 hω ha n
      _ = M * (Q * Real.exp (-s)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := hs1.le
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (hs₀ s hs2 ω hω N)
    have := tc_hst (j := j) hs3 hω zero_mem_disc n
    simp only [mob_zero_left] at this
    rw [this]
  · exact (neg_le_neg hk1.le).trans (re_deriv_hst hz j s hω)

end

end

end TaylorSeriesCentre
