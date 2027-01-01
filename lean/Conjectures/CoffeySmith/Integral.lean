import Conjectures.CoffeySmith.Local
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The mean square of `F'` on circles of radius `r = 1 - d`

Here `F'(z) = s² (zetaE' / zetaE) (s)` with `s = 1 / (1 - z)`. Assuming the Riemann hypothesis, the
integral of `‖F'‖²` over the circle of radius `r = 1 - d`, `11/12 ≤ r < 1`, is
`O(d ^ (-3/2) log² (6/d))`.
-/

open Complex Metric Set MeasureTheory
open ErdosTuranConjugacyClassOrders (zetaE zetaE_eq)

namespace CoffeySmith

/-- Under RH, `(s - 1) ζ(s)` does not vanish on `Re s > 1/2`. -/
lemma zetaE_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    zetaE s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · rw [zetaE_one]; exact one_ne_zero
  intro h
  rw [zetaE_eq_mul_zeta (by linarith) h1, mul_eq_zero, sub_eq_zero] at h
  have h0 := h.resolve_left h1
  have := hRH s h0 (fun ⟨n, hn⟩ => by
    rw [hn] at hs
    norm_num at hs
    linarith [n.cast_nonneg (α := ℝ)]) h1
  linarith

/-- Under RH, the zeros of `(s - 1) ζ(s)` with `Re s ≥ 1/4` lie on the critical line. -/
lemma re_eq_half_of_zero (hRH : RiemannHypothesis) {ρ : ℂ} (h : zetaE ρ = 0)
    (hρ : 1 / 4 ≤ ρ.re) : ρ.re = 1 / 2 := by
  have h1 : ρ ≠ 1 := by
    rintro rfl
    rw [zetaE_one] at h
    exact one_ne_zero h
  rw [zetaE_eq_mul_zeta (by linarith) h1, mul_eq_zero, sub_eq_zero] at h
  exact hRH ρ (h.resolve_left h1) (fun ⟨n, hn⟩ => by
    rw [hn] at hρ
    norm_num at hρ
    linarith [n.cast_nonneg (α := ℝ)]) h1

/-- `|1 - r e^{iθ}|²`. -/
noncomputable def Dsq (r θ : ℝ) : ℝ := 1 - 2 * r * Real.cos θ + r ^ 2

/-- The point `s = 1 / (1 - r e^{iθ})`. -/
noncomputable def sPt (r θ : ℝ) : ℂ := (1 - circleMap 0 r θ)⁻¹

lemma circleMap_re (r θ : ℝ) : (circleMap 0 r θ).re = r * Real.cos θ := by
  simp [circleMap, exp_ofReal_mul_I_re]

lemma circleMap_im (r θ : ℝ) : (circleMap 0 r θ).im = r * Real.sin θ := by
  simp [circleMap, exp_ofReal_mul_I_im]

lemma normSq_one_sub (r θ : ℝ) : normSq (1 - circleMap 0 r θ) = Dsq r θ := by
  rw [normSq_apply, sub_re, sub_im, one_re, one_im, circleMap_re, circleMap_im, Dsq]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

lemma sPt_re (r θ : ℝ) : (sPt r θ).re = (1 - r * Real.cos θ) / Dsq r θ := by
  rw [sPt, inv_re, normSq_one_sub, sub_re, one_re, circleMap_re]

lemma sPt_im (r θ : ℝ) : (sPt r θ).im = r * Real.sin θ / Dsq r θ := by
  rw [sPt, inv_im, normSq_one_sub, sub_im, one_im, circleMap_im, zero_sub, neg_neg]

lemma normSq_sPt (r θ : ℝ) : ‖sPt r θ‖ ^ 2 = (Dsq r θ)⁻¹ := by
  rw [← normSq_eq_norm_sq, sPt, normSq_inv, normSq_one_sub]

section Geometry

variable {r θ : ℝ}

lemma Dsq_pos (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < Dsq r θ := by
  have h1 : (1 - r) ^ 2 ≤ Dsq r θ := by
    rw [Dsq]
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr0]
  have : 0 < 1 - r := by linarith
  exact lt_of_lt_of_le (by positivity) h1

lemma Dsq_le_four (hr0 : 0 ≤ r) (hr1 : r < 1) : Dsq r θ ≤ 4 := by
  rw [Dsq]
  nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hr0]

lemma Dsq_ge_theta (hr : 1 / 2 ≤ r) (hr1 : r < 1) (hθ : |θ| ≤ Real.pi) :
    (1 - r) ^ 2 + θ ^ 2 / 5 ≤ Dsq r θ := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq hθ
  have h2 : θ ^ 2 / 5 ≤ 2 / Real.pi ^ 2 * θ ^ 2 := by
    have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h3 : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg θ)
    linarith
  have h4 : 2 * r * Real.cos θ ≤ 2 * r * (1 - 2 / Real.pi ^ 2 * θ ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : 0 ≤ (2 * r - 1) * (2 / Real.pi ^ 2 * θ ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  rw [Dsq]; nlinarith

lemma sPt_re_sub (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (sPt r θ).re - 1 / 2 = (1 - r ^ 2) / (2 * Dsq r θ) := by
  have := (Dsq_pos (θ := θ) hr0 hr1).ne'
  rw [sPt_re, eq_div_iff (by positivity)]
  field_simp
  rw [Dsq]; ring

lemma half_lt_sPt_re (hr0 : 0 ≤ r) (hr1 : r < 1) : 1 / 2 < (sPt r θ).re := by
  have h1 := sPt_re_sub (θ := θ) hr0 hr1
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  have := Dsq_pos (θ := θ) hr0 hr1
  have : 0 < (1 - r ^ 2) / (2 * Dsq r θ) := by positivity
  linarith

end Geometry

/-- A set of angles on which `Re s` stays bounded (it is used for `r ≥ 11/12`). -/
def farSet (r : ℝ) : Set ℝ := {θ | (1 - r) / 3 ≤ Dsq r θ}

open Classical in
/-- The contribution of one zero `1/2 + iγ`. -/
noncomputable def zeroKernel (r γ θ : ℝ) : ℝ :=
  if θ ∈ farSet r ∧ |(sPt r θ).im - γ| ≤ 2 then
    (‖sPt r θ‖ ^ 2) ^ 2 / ‖sPt r θ - (1 / 2 + γ * I)‖ ^ 2 else 0

lemma zeroKernel_nonneg (r γ θ : ℝ) : 0 ≤ zeroKernel r γ θ := by
  unfold zeroKernel
  split_ifs <;> positivity

lemma measurable_Dsq (r : ℝ) : Measurable (Dsq r) := by
  unfold Dsq; fun_prop

lemma measurable_sPt (r : ℝ) : Measurable (sPt r) :=
  ((continuous_const.sub (continuous_circleMap 0 r)).measurable).inv

lemma measurable_zeroKernel (r γ : ℝ) : Measurable (zeroKernel r γ) := by
  classical
  have hs := measurable_sPt r
  unfold zeroKernel
  refine Measurable.ite (MeasurableSet.inter (measurableSet_le measurable_const (measurable_Dsq r))
    (measurableSet_le (continuous_abs.measurable.comp ((measurable_im.comp hs).sub_const γ))
      measurable_const)) ?_
    measurable_const
  exact (hs.norm.pow_const 2 |>.pow_const 2).div ((hs.sub_const _).norm.pow_const 2)

lemma integrable_cauchy {a c : ℝ} (ha : 0 < a) (γ : ℝ) :
    Integrable (fun x => c / (a ^ 2 + (x - γ) ^ 2)) ∧
      ∫ x, c / (a ^ 2 + (x - γ) ^ 2) = c * Real.pi / a := by
  have h : (fun x => c / (a ^ 2 + (x - γ) ^ 2)) =
      fun x => (c / a ^ 2) * (fun y => (1 + y ^ 2)⁻¹) ((x - γ) / a) := by
    funext x
    have h1 : a ^ 2 + (x - γ) ^ 2 ≠ 0 := by positivity
    simp only
    field_simp
  rw [h]
  refine ⟨((integrable_inv_one_add_sq.comp_div ha.ne').comp_sub_right γ).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => (1 + (x / a) ^ 2)⁻¹) γ,
    Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) a, integral_univ_inv_one_add_sq,
    abs_of_pos ha, smul_eq_mul]
  field_simp

section Kernel

variable {r : ℝ}

/-- The imaginary part of `s` has derivative at most `-‖s‖² / 4` where `Re s` stays bounded. -/
lemma im_deriv (hr : 11 / 12 ≤ r) (hr1 : r < 1) {θ : ℝ} (hθ : θ ∈ farSet r) :
    ∃ v : ℝ, HasDerivAt (fun x => (sPt r x).im) v θ ∧ (Dsq r θ)⁻¹ / 4 ≤ -v := by
  have hr0 : 0 ≤ r := by linarith
  have hD := Dsq_pos (θ := θ) hr0 hr1
  have hf : (fun x => (sPt r x).im) = fun x => r * Real.sin x / Dsq r x :=
    funext fun x => sPt_im r x
  have h1 : HasDerivAt (Dsq r) (2 * r * Real.sin θ) θ := by
    have := (((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_sub 1).add_const (r ^ 2)
    refine this.congr_deriv ?_
    ring
  have h9 : HasDerivAt (fun x => r * Real.sin x / Dsq r x)
      ((r * Real.cos θ * Dsq r θ - r * Real.sin θ * (2 * r * Real.sin θ)) / Dsq r θ ^ 2) θ :=
    ((Real.hasDerivAt_sin θ).const_mul r).div h1 hD.ne'
  rw [← hf] at h9
  refine ⟨_, h9, ?_⟩
  have hnum : r * Real.cos θ * Dsq r θ - r * Real.sin θ * (2 * r * Real.sin θ) ≤
      -(Dsq r θ / 4) := by
    have h2 : r * Real.cos θ * Dsq r θ - r * Real.sin θ * (2 * r * Real.sin θ) =
        r * ((1 - r) ^ 2 * Real.cos θ + (1 - r) ^ 2 - Dsq r θ) := by
      rw [Dsq]
      linear_combination -2 * r ^ 2 * Real.sin_sq_add_cos_sq θ
    have h3 : (1 - r) ^ 2 * Real.cos θ ≤ (1 - r) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (Real.cos_le_one θ)
    have h4 : (1 - r) / 3 ≤ Dsq r θ := hθ
    have h5 : 4 * (1 - r) ^ 2 ≤ Dsq r θ := by nlinarith
    have h6 : r * ((1 - r) ^ 2 * Real.cos θ + (1 - r) ^ 2 - Dsq r θ) ≤ r * (-(Dsq r θ) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hr0
    rw [h2]
    nlinarith
  have h7 := div_le_div_of_nonneg_right hnum (sq_nonneg (Dsq r θ))
  have h8 : -(Dsq r θ / 4) / Dsq r θ ^ 2 = -((Dsq r θ)⁻¹ / 4) := by
    field_simp
  linarith

/-- Near the height `γ` the quantity `‖s‖²` is comparable to `1 + γ²`. -/
lemma comparable {u σ t γ : ℝ} (huσ : u = σ ^ 2 + t ^ 2) (hσ0 : 0 ≤ σ - 1 / 2)
    (hσ3 : σ - 1 / 2 ≤ 3) (hulow : 1 / 4 ≤ u) (hγ : |t - γ| ≤ 2) :
    (1 + γ ^ 2) / 68 ≤ u ∧ u ≤ 68 * (1 + γ ^ 2) := by
  have hγ' := abs_le.1 hγ
  have hσ4 : σ ^ 2 ≤ 49 / 4 := by nlinarith
  rcases le_or_gt 4 |γ| with h4 | h4
  · have hγ2 : 16 ≤ γ ^ 2 := by nlinarith [sq_abs γ]
    have habs : |t| ≤ |γ| + 2 ∧ |γ| - 2 ≤ |t| := by
      have h1 := abs_sub_abs_le_abs_sub t γ
      have h2 := abs_sub_abs_le_abs_sub γ t
      rw [abs_sub_comm γ t] at h2
      exact ⟨by linarith, by linarith⟩
    have hlow : γ ^ 2 / 4 ≤ t ^ 2 := by
      rw [← sq_abs t, ← sq_abs γ]
      nlinarith [habs.2]
    have hup : t ^ 2 ≤ 9 / 4 * γ ^ 2 := by
      rw [← sq_abs t, ← sq_abs γ]
      nlinarith [habs.1, abs_nonneg t]
    rw [huσ]
    constructor <;> nlinarith [sq_nonneg σ]
  · have hγ2 : γ ^ 2 ≤ 16 := by nlinarith [sq_abs γ, abs_nonneg γ]
    have ht2 : t ^ 2 ≤ 36 := by
      have := abs_lt.1 h4
      nlinarith
    refine ⟨by linarith, ?_⟩
    rw [huσ]; nlinarith

/-- Pointwise domination of the kernel by the Jacobian times a Cauchy density. -/
lemma zeroKernel_le (hr : 11 / 12 ≤ r) (hr1 : r < 1) (γ θ : ℝ) {v : ℝ}
    (hθ : θ ∈ farSet r) (hv : (Dsq r θ)⁻¹ / 4 ≤ -v) :
    zeroKernel r γ θ ≤ |v| * (4 * (68 * (1 + γ ^ 2)) /
      (((1 - r) * (1 + γ ^ 2) / 136) ^ 2 + ((sPt r θ).im - γ) ^ 2)) := by
  have hr0 : 0 ≤ r := by linarith
  have hD := Dsq_pos (θ := θ) hr0 hr1
  unfold zeroKernel
  split_ifs with h
  swap
  · positivity
  obtain ⟨-, hγ⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖sPt r θ‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (sPt r θ).re := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (sPt r θ).im := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 + γ ^ 2 := ⟨_, rfl⟩
  rw [← ht] at hγ
  rw [← hu, ← ht, ← hG]
  have hG1 : 1 ≤ G := by rw [hG]; nlinarith
  have huD : u = (Dsq r θ)⁻¹ := hu.trans (normSq_sPt r θ)
  have hu0 : 0 < u := by rw [huD]; positivity
  have huv : u / 4 ≤ |v| := by rw [huD]; exact hv.trans (neg_le_abs v)
  have huσ : u = σ ^ 2 + t ^ 2 := by
    rw [hu, ← normSq_eq_norm_sq, normSq_apply, ← hσ, ← ht]; ring
  have hσ2 : σ - 1 / 2 = (1 - r ^ 2) * u / 2 := by
    rw [hσ, sPt_re_sub hr0 hr1, huD]; field_simp
  have hr2 : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  have hσ3 : σ - 1 / 2 ≤ 3 := by
    rw [hσ, sPt_re_sub hr0 hr1, div_le_iff₀ (by positivity)]
    have h4 : (1 - r) / 3 ≤ Dsq r θ := hθ
    nlinarith
  have hσ0 : 0 ≤ σ - 1 / 2 := by
    rw [hσ2]; have : 0 ≤ 1 - r ^ 2 := by linarith
    positivity
  have hulow : 1 / 4 ≤ u := by
    rw [huD, le_inv_comm₀ (by norm_num) hD]
    have := Dsq_le_four (θ := θ) hr0 hr1
    linarith
  have hcomp : G / 68 ≤ u ∧ u ≤ 68 * G := by
    rw [hG]; exact comparable huσ hσ0 hσ3 hulow hγ
  have hnorm : ‖sPt r θ - (1 / 2 + γ * I)‖ ^ 2 = (σ - 1 / 2) ^ 2 + (t - γ) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [← hσ, ← ht]; ring
  have ha : (1 - r) * G / 136 ≤ σ - 1 / 2 := by
    rw [hσ2]
    have : (1 - r) * (G / 68) ≤ (1 - r ^ 2) * u :=
      mul_le_mul hr2 hcomp.1 (by positivity) (by nlinarith)
    linarith
  have ha0 : 0 < (1 - r) * G / 136 := by
    have : 0 < 1 - r := by linarith
    positivity
  have hden : ((1 - r) * G / 136) ^ 2 + (t - γ) ^ 2 ≤ (σ - 1 / 2) ^ 2 + (t - γ) ^ 2 := by
    have := pow_le_pow_left₀ ha0.le ha 2
    linarith
  have hden0 : 0 < ((1 - r) * G / 136) ^ 2 + (t - γ) ^ 2 := by positivity
  rw [hnorm, ← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ hden0 hden
  have h1 : u * u ≤ (4 * |v|) * (68 * G) :=
    mul_le_mul (by linarith) hcomp.2 hu0.le (by positivity)
  nlinarith

lemma mem_farSet_iff_of_abs {θ : ℝ} : -θ ∈ farSet r ↔ θ ∈ farSet r := by
  simp [farSet, Dsq]

lemma zeroKernel_neg (γ θ : ℝ) : zeroKernel r γ (-θ) = zeroKernel r (-γ) θ := by
  have h1 : (sPt r (-θ)).im = -(sPt r θ).im := by
    rw [sPt_im, sPt_im, Real.sin_neg, show Dsq r (-θ) = Dsq r θ by simp [Dsq]]; ring
  have h2 : (sPt r (-θ)).re = (sPt r θ).re := by
    rw [sPt_re, sPt_re, Real.cos_neg, show Dsq r (-θ) = Dsq r θ by simp [Dsq]]
  have h3 : ‖sPt r (-θ)‖ ^ 2 = ‖sPt r θ‖ ^ 2 := by
    rw [normSq_sPt, normSq_sPt, show Dsq r (-θ) = Dsq r θ by simp [Dsq]]
  have h4 : ‖sPt r (-θ) - (1 / 2 + γ * I)‖ ^ 2 =
      ‖sPt r θ - (1 / 2 + ((-γ : ℝ) : ℂ) * I)‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp [h1, h2]; ring
  have h5 : |(sPt r (-θ)).im - γ| = |(sPt r θ).im - -γ| := by
    rw [h1, ← abs_neg]; congr 1; ring
  have h6 : (-θ ∈ farSet r ∧ |(sPt r (-θ)).im - γ| ≤ 2) ↔
      (θ ∈ farSet r ∧ |(sPt r θ).im - -γ| ≤ 2) := by rw [mem_farSet_iff_of_abs, h5]
  unfold zeroKernel
  by_cases h : θ ∈ farSet r ∧ |(sPt r θ).im - -γ| ≤ 2
  · rw [ite_eq_left (h6.2 h), ite_eq_left h, h3, h4]
  · rw [ite_eq_right (mt h6.1 h), ite_eq_right h]

lemma lintegral_zeroKernel_half (hr : 11 / 12 ≤ r) (hr1 : r < 1) (γ : ℝ) :
    ∫⁻ θ in Icc 0 Real.pi, ENNReal.ofReal (zeroKernel r γ θ) ≤
      ENNReal.ofReal (4 * 68 * 136 * Real.pi / (1 - r)) := by
  have hr0 : 0 ≤ r := by linarith
  set S := Icc 0 Real.pi ∩ farSet r with hS
  have hSm : MeasurableSet S :=
    measurableSet_Icc.inter (measurableSet_le measurable_const (measurable_Dsq r))
  have hzero : ∫⁻ θ in Icc 0 Real.pi, ENNReal.ofReal (zeroKernel r γ θ) =
      ∫⁻ θ in S, ENNReal.ofReal (zeroKernel r γ θ) := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator hSm]
    refine lintegral_congr fun θ => ?_
    by_cases h : θ ∈ farSet r
    · simp [Set.indicator, hS, h]
    · have : zeroKernel r γ θ = 0 := by
        unfold zeroKernel; exact ite_eq_right fun h' => h h'.1
      simp [Set.indicator, this]
  have hconv : Convex ℝ S := by
    refine Set.OrdConnected.convex ⟨fun x hx y hy z hz => ?_⟩
    have hzI : z ∈ Icc 0 Real.pi := ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩
    refine ⟨hzI, ?_⟩
    have h1 : (1 - r) / 3 ≤ Dsq r x := hx.2
    change (1 - r) / 3 ≤ Dsq r z
    have := Real.cos_le_cos_of_nonneg_of_le_pi hx.1.1 hzI.2 hz.1
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * r by linarith)
    simp only [Dsq] at h1 ⊢; linarith
  have hder : ∀ θ ∈ S, ∃ v : ℝ, HasDerivAt (fun x => (sPt r x).im) v θ ∧
      (Dsq r θ)⁻¹ / 4 ≤ -v := fun θ hθ => im_deriv hr hr1 hθ.2
  choose! v hv hvle using hder
  have hanti : StrictAntiOn (fun x => (sPt r x).im) S := by
    refine strictAntiOn_of_deriv_neg hconv
      (fun θ hθ => (hv θ hθ).continuousAt.continuousWithinAt) fun θ hθ => ?_
    have hθ' := interior_subset hθ
    rw [(hv θ hθ').deriv]
    have h1 := Dsq_pos (θ := θ) hr0 hr1
    have h2 : 0 < (Dsq r θ)⁻¹ / 4 := by positivity
    linarith [hvle θ hθ']
  set a := (1 - r) * (1 + γ ^ 2) / 136 with ha
  have ha0 : 0 < a := by
    have : 0 < 1 - r := by linarith
    have : 0 < 1 + γ ^ 2 := by positivity
    positivity
  set g : ℝ → ℝ := fun x => 4 * (68 * (1 + γ ^ 2)) / (a ^ 2 + (x - γ) ^ 2) with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; positivity
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul hSm
    (fun θ hθ => (hv θ hθ).hasDerivWithinAt) hanti.injOn (fun x => ENNReal.ofReal (g x))
  rw [hzero]
  refine (setLIntegral_mono' hSm fun θ hθ => ?_).trans (hcv.symm.le.trans
    ((setLIntegral_le_lintegral _ _).trans ?_))
  · rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (zeroKernel_le hr hr1 γ θ hθ.2 (hvle θ hθ))
  obtain ⟨hint, hval⟩ := integrable_cauchy (c := 4 * (68 * (1 + γ ^ 2))) ha0 γ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hg0)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hval, ha]
  have : 1 - r ≠ 0 := by linarith
  have : 1 + γ ^ 2 ≠ 0 := by positivity
  field_simp

lemma zeroKernel_le_bound (hr0 : 0 ≤ r) (hr1 : r < 1) (γ θ : ℝ) :
    zeroKernel r γ θ ≤ (3 / (1 - r)) ^ 2 / ((1 - r) / 8) ^ 2 := by
  unfold zeroKernel
  split_ifs with h
  swap
  · positivity
  have hd : 0 < 1 - r := by linarith
  have hD := Dsq_pos (θ := θ) hr0 hr1
  have h4 : (1 - r) / 3 ≤ Dsq r θ := h.1
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · rw [normSq_sPt]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [inv_eq_one_div, div_le_div_iff₀ hD hd]; linarith
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 := sPt_re_sub (θ := θ) hr0 hr1
    have h2 : (1 - r) / 8 ≤ (1 - r ^ 2) / (2 * Dsq r θ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h5 := Dsq_le_four (θ := θ) hr0 hr1
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * (1 - r) by linarith)
      nlinarith
    refine le_trans ?_ (re_le_norm _)
    simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_zero, add_zero, div_ofNat_re, one_re]
    linarith

lemma integrableOn_zeroKernel (hr0 : 0 ≤ r) (hr1 : r < 1) (γ a b : ℝ) :
    IntegrableOn (zeroKernel r γ) (Icc a b) := by
  refine Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
    (measurable_zeroKernel r γ).aestronglyMeasurable
    (M := (3 / (1 - r)) ^ 2 / ((1 - r) / 8) ^ 2) (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (zeroKernel_nonneg _ _ _)]
  exact zeroKernel_le_bound hr0 hr1 γ θ

lemma integral_zeroKernel (hr : 11 / 12 ≤ r) (hr1 : r < 1) (γ : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, zeroKernel r γ θ ≤ 8 * 68 * 136 * Real.pi / (1 - r) := by
  have hr0 : 0 ≤ r := by linarith
  have hπ := Real.pi_pos
  have hd : 0 < 1 - r := by linarith
  have hhalf : ∀ γ : ℝ, ∫ θ in (0 : ℝ)..Real.pi, zeroKernel r γ θ ≤
      4 * 68 * 136 * Real.pi / (1 - r) := by
    intro γ
    rw [intervalIntegral.integral_of_le hπ.le, ← integral_Icc_eq_integral_Ioc,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun θ => zeroKernel_nonneg r γ θ)
        (measurable_zeroKernel r γ).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_zeroKernel_half hr hr1 γ)
  have hint : ∀ a b : ℝ, IntervalIntegrable (zeroKernel r γ) volume a b := fun a b =>
    intervalIntegrable_iff.2 ((integrableOn_zeroKernel hr0 hr1 γ _ _).mono_set
      (uIoc_subset_uIcc))
  have hneg : ∫ θ in (-Real.pi)..0, zeroKernel r γ θ = ∫ θ in (0 : ℝ)..Real.pi,
      zeroKernel r (-γ) θ := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg, neg_zero]
    simp only [zeroKernel_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) 0) (hint 0 Real.pi),
    hneg]
  refine (add_le_add (hhalf (-γ)) (hhalf γ)).trans (le_of_eq ?_)
  ring

end Kernel

lemma logDeriv_zetaE_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    logDeriv zetaE s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have hev : zetaE =ᶠ[nhds s] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
    exact zetaE_eq hw
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply]
  change logDeriv ((fun w : ℂ => w - 1) * riemannZeta) s = _
  rw [logDeriv_mul (f := fun w : ℂ => w - 1) (g := riemannZeta) s (sub_ne_zero.2 h1) hz
      (by fun_prop) (differentiableAt_riemannZeta h1),
    logDeriv_apply, logDeriv_apply, deriv_sub_const, deriv_id'']

/-- The bound `‖s²‖ ‖zetaE'/zetaE‖ ≤ …` in the region `Re s ≥ 2`. -/
lemma far_region : ∃ C : ℝ, 0 ≤ C ∧ ∀ r θ : ℝ, 11 / 12 ≤ r → r < 1 → |θ| ≤ Real.pi →
    2 ≤ (sPt r θ).re → ‖sPt r θ ^ 2 * logDeriv zetaE (sPt r θ)‖ ^ 2 ≤
      40 / ((1 - r) ^ 2 + θ ^ 2) + C / ((1 - r) * ((1 - r) + θ ^ 2)) := by
  obtain ⟨C0, hC0, hz⟩ := logDeriv_zeta_far
  refine ⟨192 * C0 ^ 2, by positivity, fun r θ hr hr1 hθ h2 => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have hd : 0 < 1 - r := by linarith
  have hD := Dsq_pos (θ := θ) hr0 hr1
  have hDθ := Dsq_ge_theta (θ := θ) (by linarith : 1 / 2 ≤ r) hr1 hθ
  set s := sPt r θ with hs
  set u : ℝ := ‖s‖ ^ 2 with hu
  have huD : u = (Dsq r θ)⁻¹ := normSq_sPt r θ
  have hr2 : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
  have hr3 : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  have hσ : s.re - 1 / 2 = (1 - r ^ 2) / (2 * Dsq r θ) := sPt_re_sub hr0 hr1
  have hDle : Dsq r θ ≤ 2 * (1 - r) / 3 := by
    have h3 : 3 / 2 ≤ (1 - r ^ 2) / (2 * Dsq r θ) := by linarith
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have hre : (1 - r) * u / 2 ≤ s.re := by
    have h3 : (1 - r) * u / 2 ≤ (1 - r ^ 2) / (2 * Dsq r θ) := by
      rw [huD, le_div_iff₀ (by positivity),
        show (1 - r) * (Dsq r θ)⁻¹ / 2 * (2 * Dsq r θ) = 1 - r by field_simp]
      exact hr3
    linarith
  have hw : ‖s / (s - 1)‖ ≤ 2 := by
    have h3 : s / (s - 1) = (circleMap 0 r θ)⁻¹ := by
      have h4 : (1 : ℂ) - circleMap 0 r θ ≠ 0 := by
        intro h
        have := normSq_one_sub r θ
        rw [h, map_zero] at this
        linarith
      have h5 : s - 1 = circleMap 0 r θ * s := by
        rw [hs, sPt]; field_simp; ring
      have h6 : s ≠ 0 := by rw [hs, sPt]; exact inv_ne_zero h4
      rw [h5, div_mul_cancel_right₀ h6]
    rw [h3, norm_inv, norm_circleMap_zero, abs_of_nonneg hr0, inv_eq_one_div,
      div_le_iff₀ (by linarith)]
    linarith
  have hu0 : 0 < u := by rw [huD]; positivity
  have hpow : u * (2 : ℝ) ^ (-s.re) ≤ 4 / (1 - r) := by
    have h3 : s.re / 2 ≤ (2 : ℝ) ^ s.re := by
      rw [Real.rpow_def_of_pos two_pos]
      have h4 := Real.add_one_le_exp (Real.log 2 * s.re)
      have h5 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ s.re by linarith)
      linarith
    have h7 : (1 - r) * u / 4 ≤ (2 : ℝ) ^ s.re := by linarith
    rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos two_pos _) hd]
    linarith
  have hmain : ‖s ^ 2 * logDeriv zetaE s‖ ≤ 2 * ‖s‖ + 4 * C0 / (1 - r) := by
    rw [logDeriv_zetaE_of_one_lt (by linarith), mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show s ^ 2 * (1 / (s - 1)) = s * (s / (s - 1)) by ring, norm_mul, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    · rw [norm_mul, norm_pow, ← hu]
      refine (mul_le_mul_of_nonneg_left (hz s h2) hu0.le).trans ?_
      have := mul_le_mul_of_nonneg_left hpow hC0
      calc u * (C0 * (2 : ℝ) ^ (-s.re)) = C0 * (u * (2 : ℝ) ^ (-s.re)) := by ring
        _ ≤ C0 * (4 / (1 - r)) := this
        _ = 4 * C0 / (1 - r) := by ring
  have h1 : 8 * u ≤ 40 / ((1 - r) ^ 2 + θ ^ 2) := by
    rw [huD, ← div_eq_mul_inv, div_le_div_iff₀ hD (by positivity)]
    linarith
  have h3 : 32 * C0 ^ 2 / (1 - r) ^ 2 ≤
      192 * C0 ^ 2 / ((1 - r) * ((1 - r) + θ ^ 2)) := by
    have h4 : (1 - r) + θ ^ 2 ≤ 6 * (1 - r) := by
      have := sq_nonneg (1 - r)
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 32 * C0 ^ 2 * (1 - r) by positivity)
    nlinarith
  have h5 := pow_le_pow_left₀ (norm_nonneg _) hmain 2
  have h6 : (2 * ‖s‖ + 4 * C0 / (1 - r)) ^ 2 ≤ 8 * u + 32 * C0 ^ 2 / (1 - r) ^ 2 := by
    have h7 := add_sq_le (a := 2 * ‖s‖) (b := 4 * C0 / (1 - r))
    have h8 : ∀ a b e : ℝ, 2 * ((2 * a) ^ 2 + (4 * b / e) ^ 2) =
        8 * a ^ 2 + 32 * b ^ 2 / e ^ 2 := fun a b e => by ring
    rw [hu]; exact h7.trans_eq (h8 _ _ _)
  linarith

/-- Pointwise bound for `‖s² (zetaE'/zetaE)(s)‖²` under RH. -/
lemma pointwise (hRH : RiemannHypothesis) : ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
    (∀ t : ℝ, ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ Z, zetaE ρ = 0 ∧ ‖ρ - (2 + t * I)‖ ≤ 13 / 8) ∧
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ K * Real.log (|t| + 4) ∧
      ∀ s : ℂ, ‖s - (2 + t * I)‖ ≤ 49 / 32 → zetaE s ≠ 0 →
        ‖logDeriv zetaE s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ K * Real.log (|t| + 4)) ∧
    ∀ r θ : ℝ, 11 / 12 ≤ r → r < 1 → |θ| ≤ Real.pi →
    ∀ (T : Finset ℤ) (Z : ℤ → Finset ℂ) (m : ℤ → ℂ → ℕ) (Λ : ℝ), 1 ≤ Λ →
    ((sPt r θ).re < 2 → round (2 * (sPt r θ).im) ∈ T) →
    (∀ k ∈ T, (∀ ρ ∈ Z k, zetaE ρ = 0 ∧ ‖ρ - (2 + ((k : ℝ) / 2 : ℝ) * I)‖ ≤ 13 / 8) ∧
      (∑ ρ ∈ Z k, (m k ρ : ℝ)) ≤ K * Λ ∧
      ∀ s : ℂ, ‖s - (2 + ((k : ℝ) / 2 : ℝ) * I)‖ ≤ 49 / 32 → zetaE s ≠ 0 →
        ‖logDeriv zetaE s - ∑ ρ ∈ Z k, (m k ρ : ℂ) / (s - ρ)‖ ≤ K * Λ) →
    ‖sPt r θ ^ 2 * logDeriv zetaE (sPt r θ)‖ ^ 2 ≤
      40 / ((1 - r) ^ 2 + θ ^ 2) + C * Λ ^ 2 / ((1 - r) * ((1 - r) + θ ^ 2)) +
        2 * K * Λ * ∑ k ∈ T, ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ := by
  obtain ⟨K, hK, hloc⟩ := local_zeros
  obtain ⟨C0, hC0, hfar⟩ := far_region
  refine ⟨K, C0 + 128 * K ^ 2, hK, by positivity, hloc,
    fun r θ hr hr1 hθ T Z m Λ hΛ hk hZ => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have hd : 0 < 1 - r := by linarith
  have hD := Dsq_pos (θ := θ) hr0 hr1
  have hsum0 : 0 ≤ ∑ k ∈ T, ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (zeroKernel_nonneg _ _ _)
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  set Q : ℝ := (1 - r) * ((1 - r) + θ ^ 2) with hQ
  have hQ0 : 0 < Q := by positivity
  rcases le_or_gt 2 (sPt r θ).re with h2 | h2
  · refine (hfar r θ hr hr1 hθ h2).trans ?_
    have h3 : C0 / Q ≤ (C0 + 128 * K ^ 2) * Λ ^ 2 / Q := by
      refine div_le_div_of_nonneg_right ?_ hQ0.le
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hΛ2)
    have h4 : 0 ≤ 2 * K * Λ * ∑ k ∈ T, ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ :=
      mul_nonneg (by positivity) hsum0
    linarith
  set s := sPt r θ with hs
  set u : ℝ := ‖s‖ ^ 2 with hu
  have huD : u = (Dsq r θ)⁻¹ := normSq_sPt r θ
  have hu0 : 0 < u := by rw [huD]; positivity
  have hσ : s.re - 1 / 2 = (1 - r ^ 2) / (2 * Dsq r θ) := sPt_re_sub hr0 hr1
  have hhalf : 1 / 2 < s.re := half_lt_sPt_re hr0 hr1
  have hfarS : θ ∈ farSet r := by
    have h3 : (1 - r ^ 2) / (2 * Dsq r θ) < 3 / 2 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h3
    have h4 : 1 - r ≤ 1 - r ^ 2 := by nlinarith
    change (1 - r) / 3 ≤ Dsq r θ
    linarith
  set k := round (2 * s.im) with hk'
  have hkT : k ∈ T := hk h2
  obtain ⟨hZk, hmk, happ⟩ := hZ k hkT
  have hround : |s.im - (k : ℝ) / 2| ≤ 1 / 4 := by
    have := abs_sub_round (2 * s.im)
    rw [← hk'] at this
    rw [show s.im - (k : ℝ) / 2 = (2 * s.im - k) / 2 by ring, abs_div, abs_two]
    linarith
  have hsne : zetaE s ≠ 0 := zetaE_ne_zero_of_RH hRH hhalf
  have hdist : ‖s - (2 + ((k : ℝ) / 2 : ℝ) * I)‖ ≤ 49 / 32 := by
    have h3 : ‖s - (2 + ((k : ℝ) / 2 : ℝ) * I)‖ ^ 2 =
        (s.re - 2) ^ 2 + (s.im - (k : ℝ) / 2) ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp; ring
    have h4 : (s.re - 2) ^ 2 ≤ 9 / 4 := by nlinarith
    have h5 : (s.im - (k : ℝ) / 2) ^ 2 ≤ 1 / 16 := by
      have := abs_le.1 hround
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [h3]; linarith)
  have herr := happ s hdist hsne
  set S : ℂ := ∑ ρ ∈ Z k, (m k ρ : ℂ) / (s - ρ) with hS
  set W : ℝ := ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (zeroKernel_nonneg _ _ _)
  have hWT : W ≤ ∑ k ∈ T, ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ :=
    Finset.single_le_sum (f := fun k => ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ)
      (fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (zeroKernel_nonneg _ _ _)) hkT
  have hSW : u ^ 2 * ‖S‖ ^ 2 ≤ K * Λ * W := by
    have hCS : ‖S‖ ^ 2 ≤ (∑ ρ ∈ Z k, (m k ρ : ℝ)) *
        ∑ ρ ∈ Z k, (m k ρ : ℝ) / ‖s - ρ‖ ^ 2 := by
      have h3 : ‖S‖ ≤ ∑ ρ ∈ Z k, (m k ρ : ℝ) / ‖s - ρ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ρ _ => ?_))
        rw [norm_div, RCLike.norm_natCast]
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.cast_nonneg _)
        (fun _ _ => by positivity) fun ρ _ => le_of_eq ?_
      ring
    have hW' : W = u ^ 2 * ∑ ρ ∈ Z k, (m k ρ : ℝ) / ‖s - ρ‖ ^ 2 := by
      rw [hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      obtain ⟨hρ0, hρd⟩ := hZk ρ hρ
      have hre := (abs_le.1 ((abs_re_le_norm _).trans hρd)).1
      have him := (abs_im_le_norm _).trans hρd
      simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero, re_ofNat] at hre
      simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        add_zero, zero_add, im_ofNat] at him
      have hρre : ρ.re = 1 / 2 := re_eq_half_of_zero hRH hρ0 (by linarith)
      have hρeq : (1 / 2 + (ρ.im : ℂ) * I) = ρ := by
        apply Complex.ext <;> simp [hρre]
      have hwin : |s.im - ρ.im| ≤ 2 := by
        have := abs_sub_le s.im ((k : ℝ) / 2) ρ.im
        rw [abs_sub_comm ((k : ℝ) / 2)] at this
        linarith
      unfold zeroKernel
      rw [ite_eq_left ⟨hfarS, hwin⟩, ← hs, ← hu, hρeq]
      ring
    rw [hW']
    calc u ^ 2 * ‖S‖ ^ 2 ≤ u ^ 2 * ((K * Λ) * ∑ ρ ∈ Z k, (m k ρ : ℝ) / ‖s - ρ‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (hCS.trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hmk (Finset.sum_nonneg fun _ _ => by positivity)
      _ = _ := by ring
  have hu2 : u ^ 2 ≤ 64 / Q := by
    have h3 : (1 - r) + θ ^ 2 ≤ 8 * Dsq r θ := by
      have h4 := Dsq_ge_theta (θ := θ) (by linarith : 1 / 2 ≤ r) hr1 hθ
      have h5 : (1 - r) / 3 ≤ Dsq r θ := hfarS
      have := sq_nonneg (1 - r)
      linarith
    have h6 : u ≤ 8 / ((1 - r) + θ ^ 2) := by
      rw [huD, inv_eq_one_div, div_le_div_iff₀ hD (by positivity)]
      linarith
    have h7 := pow_le_pow_left₀ hu0.le h6 2
    refine h7.trans ?_
    rw [div_pow, hQ, show (8 : ℝ) ^ 2 = 64 by norm_num]
    refine div_le_div_of_nonneg_left (by norm_num) hQ0 ?_
    have := mul_le_mul_of_nonneg_right
      (show 1 - r ≤ (1 - r) + θ ^ 2 by linarith [sq_nonneg θ])
      (show 0 ≤ (1 - r) + θ ^ 2 by positivity)
    linarith [sq ((1 - r) + θ ^ 2)]
  have hmain : ‖s ^ 2 * logDeriv zetaE s‖ ^ 2 ≤
      2 * (u ^ 2 * ‖S‖ ^ 2) + 2 * (u ^ 2 * (K * Λ) ^ 2) := by
    have h3 : ‖logDeriv zetaE s‖ ≤ ‖S‖ + K * Λ := by
      have := norm_le_norm_add_norm_sub' (logDeriv zetaE s) S
      linarith
    rw [norm_mul, norm_pow, mul_pow, ← hu]
    have h4 := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (add_sq_le)) (sq_nonneg u)
    linarith
  have h8 : 2 * (u ^ 2 * (K * Λ) ^ 2) ≤ (C0 + 128 * K ^ 2) * Λ ^ 2 / Q := by
    have h9 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg (K * Λ))
    have h10 : 2 * (64 / Q * (K * Λ) ^ 2) = 128 * K ^ 2 * Λ ^ 2 / Q := by ring
    have h11 : 128 * K ^ 2 * Λ ^ 2 / Q ≤ (C0 + 128 * K ^ 2) * Λ ^ 2 / Q :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hQ0.le
    linarith
  have h12 : 2 * (u ^ 2 * ‖S‖ ^ 2) ≤
      2 * K * Λ * ∑ k ∈ T, ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ := by
    have := mul_le_mul_of_nonneg_left hWT (show 0 ≤ 2 * K * Λ by positivity)
    linarith
  have : 0 ≤ 40 / ((1 - r) ^ 2 + θ ^ 2) := by positivity
  linarith

/-- The mean square of `F'` on the circle of radius `r`, under RH. -/
theorem meanSquare (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 11 / 12 ≤ r → r < 1 →
    ∫ θ in (-Real.pi)..Real.pi, ‖sPt r θ ^ 2 * logDeriv zetaE (sPt r θ)‖ ^ 2 ≤
      C * (Real.log (6 / (1 - r))) ^ 2 / ((1 - r) * Real.sqrt (1 - r)) := by
  obtain ⟨K, C0, hK, hC0, hloc, hpt⟩ := pointwise hRH
  set Cz : ℝ := 104 * K ^ 2 * (8 * 68 * 136 * Real.pi) with hCz
  have hπ := Real.pi_pos
  refine ⟨40 * Real.pi + 4 * C0 * Real.pi + Cz, by positivity, fun r hr hr1 => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  set d : ℝ := 1 - r with hdd
  have hd : 0 < d := by rw [hdd]; linarith
  have hd1 : d ≤ 1 / 12 := by rw [hdd]; linarith
  set Λ : ℝ := Real.log (6 / d) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hd]
    have h1 := Real.exp_one_lt_d9
    have h2 := mul_le_mul_of_nonneg_left hd1 (Real.exp_pos 1).le
    linarith
  set q : ℝ := Real.sqrt d with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hd
  have hqq : q ^ 2 = d := Real.sq_sqrt hd.le
  have hq1 : q ≤ 1 := by
    rw [hq, Real.sqrt_le_one]; linarith
  -- the unit windows
  set N : ℤ := ⌈4 / q⌉ + 1 with hN
  set T : Finset ℤ := Finset.Icc (-N) N with hT
  choose Z m hZ using fun k : ℤ => hloc ((k : ℝ) / 2)
  have hceil : (⌈4 / q⌉ : ℝ) ≤ 4 / q + 1 := (Int.ceil_lt_add_one _).le
  have h4q : (1 : ℝ) ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
  have h4q' : 4 / q = 4 * (1 / q) := by ring
  have hN0 : 0 ≤ N := by
    have : (0 : ℤ) ≤ ⌈4 / q⌉ := Int.ceil_nonneg (by positivity)
    omega
  have hNr : (N : ℝ) ≤ 4 / q + 2 := by
    rw [hN]; push_cast; linarith
  have hcard : (T.card : ℝ) ≤ 13 / q := by
    have h1 : (T.card : ℤ) = 2 * N + 1 := by
      rw [hT, Int.card_Icc]; omega
    have h2 : (T.card : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast h1
    rw [h2, show 13 / q = 13 * (1 / q) by ring]
    linarith
  have hZT : ∀ k ∈ T, (∀ ρ ∈ Z k, zetaE ρ = 0 ∧ ‖ρ - (2 + ((k : ℝ) / 2 : ℝ) * I)‖ ≤ 13 / 8) ∧
      (∑ ρ ∈ Z k, (m k ρ : ℝ)) ≤ K * (2 * Λ) ∧
      ∀ s : ℂ, ‖s - (2 + ((k : ℝ) / 2 : ℝ) * I)‖ ≤ 49 / 32 → zetaE s ≠ 0 →
        ‖logDeriv zetaE s - ∑ ρ ∈ Z k, (m k ρ : ℂ) / (s - ρ)‖ ≤ K * (2 * Λ) := by
    intro k hk
    have hkN : |(k : ℝ)| ≤ N := by
      rw [hT, Finset.mem_Icc] at hk
      rw [abs_le]
      exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    have hlog : Real.log (|(k : ℝ) / 2| + 4) ≤ 2 * Λ := by
      have h1 : |(k : ℝ) / 2| + 4 ≤ (6 / d) ^ 2 := by
        rw [abs_div, abs_two, div_pow, le_div_iff₀ (by positivity)]
        have h2 : |(k : ℝ)| ≤ 4 / q + 2 := hkN.trans hNr
        have h3 : 1 / q ≤ 1 / d := by
          refine one_div_le_one_div_of_le hd ?_
          rw [← hqq, sq]
          exact mul_le_of_le_one_right hq0.le hq1
        have h4 : |(k : ℝ)| ≤ 4 * (1 / d) + 2 := by linarith
        have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg d)
        have h6 : (4 * (1 / d) + 2) * d ^ 2 = 4 * d + 2 * d ^ 2 := by field_simp
        have h7 : d ^ 2 ≤ 1 := by nlinarith
        nlinarith
      refine (Real.log_le_log (by positivity) h1).trans (le_of_eq ?_)
      rw [Real.log_pow, hΛ]; norm_num
    obtain ⟨h1, h2, h3⟩ := hZ k
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left hlog hK.le),
      fun s hs hs' => (h3 s hs hs').trans (mul_le_mul_of_nonneg_left hlog hK.le)⟩
  set W : ℝ → ℝ := fun θ => ∑ k ∈ T, ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ with hW
  set P : ℝ → ℝ := fun θ => 40 / (d ^ 2 + θ ^ 2) + C0 * (2 * Λ) ^ 2 / d / (d + θ ^ 2) +
    2 * K * (2 * Λ) * W θ with hP
  have hptθ : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      ‖sPt r θ ^ 2 * logDeriv zetaE (sPt r θ)‖ ^ 2 ≤ P θ := by
    intro θ hθ
    have hθ' : |θ| ≤ Real.pi := abs_le.2 hθ
    have hwin : (sPt r θ).re < 2 → round (2 * (sPt r θ).im) ∈ T := by
      intro h2
      have hD := Dsq_pos (θ := θ) hr0 hr1
      have hσ := sPt_re_sub (θ := θ) hr0 hr1
      have h3 : (1 - r ^ 2) / (2 * Dsq r θ) < 3 / 2 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h3
      have h4 : d ≤ 1 - r ^ 2 := by rw [hdd]; nlinarith
      have h5 : d / 3 ≤ Dsq r θ := by linarith
      have h6 : (sPt r θ).im ^ 2 ≤ 3 / d := by
        have h7 : (sPt r θ).im ^ 2 ≤ ‖sPt r θ‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm _) 2
        rw [normSq_sPt] at h7
        refine h7.trans ?_
        rw [inv_eq_one_div, div_le_div_iff₀ hD hd]; linarith
      have h8 : |2 * (sPt r θ).im| ≤ 4 / q := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [sq_abs, div_pow, hqq, mul_pow]
        have : (4 : ℝ) * (3 / d) ≤ 4 ^ 2 / d := by
          rw [show (4 : ℝ) * (3 / d) = 12 / d by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hd.le
        linarith
      have h9 : |(round (2 * (sPt r θ).im) : ℝ)| ≤ N := by
        have h10 := abs_sub_round (2 * (sPt r θ).im)
        have h11 := abs_sub_abs_le_abs_sub (round (2 * (sPt r θ).im) : ℝ) (2 * (sPt r θ).im)
        rw [abs_sub_comm] at h11
        have h12 : 4 / q ≤ (⌈4 / q⌉ : ℝ) := Int.le_ceil _
        rw [hN]; push_cast; linarith
      rw [hT, Finset.mem_Icc]
      have := abs_le.1 h9
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    refine (hpt r θ hr hr1 hθ' T Z m (2 * Λ) (by linarith) hwin hZT).trans (le_of_eq ?_)
    simp only [hP, hW, div_div, ← hdd]
  have hπ' : -Real.pi ≤ Real.pi := by linarith
  have hcauchy : ∀ a c : ℝ, 0 < a → 0 ≤ c →
      IntervalIntegrable (fun θ => c / (a ^ 2 + θ ^ 2)) volume (-Real.pi) Real.pi ∧
      ∫ θ in (-Real.pi)..Real.pi, c / (a ^ 2 + θ ^ 2) ≤ c * Real.pi / a := by
    intro a c ha hc
    obtain ⟨hi, hv⟩ := integrable_cauchy (c := c) ha 0
    simp only [sub_zero] at hi hv
    refine ⟨hi.intervalIntegrable, ?_⟩
    rw [intervalIntegral.integral_of_le hπ', ← hv]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => by positivity)
  obtain ⟨hi1, hv1⟩ := hcauchy d 40 hd (by norm_num)
  obtain ⟨hi2, hv2⟩ := hcauchy q (C0 * (2 * Λ) ^ 2 / d) hq0 (by positivity)
  rw [hqq] at hi2 hv2
  have hzi : ∀ γ : ℝ, IntervalIntegrable (zeroKernel r γ) volume (-Real.pi) Real.pi := fun γ =>
    intervalIntegrable_iff.2 ((integrableOn_zeroKernel hr0 hr1 γ _ _).mono_set uIoc_subset_uIcc)
  have hki : ∀ k : ℤ, IntervalIntegrable (fun θ => ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ)
      volume (-Real.pi) Real.pi := fun k => by
    have := IntervalIntegrable.sum (Z k) (μ := volume) (a := -Real.pi) (b := Real.pi)
      (f := fun ρ θ => (m k ρ : ℝ) * zeroKernel r ρ.im θ) fun ρ _ => (hzi ρ.im).const_mul _
    simpa only [Finset.sum_fn] using this
  have hWi : IntervalIntegrable W volume (-Real.pi) Real.pi := by
    have := IntervalIntegrable.sum T (μ := volume) (a := -Real.pi) (b := Real.pi)
      (f := fun k θ => ∑ ρ ∈ Z k, (m k ρ : ℝ) * zeroKernel r ρ.im θ) fun k _ => hki k
    simpa only [Finset.sum_fn] using this
  set X : ℝ := 8 * 68 * 136 * Real.pi / d with hX
  have hX0 : 0 ≤ X := by positivity
  have hWv : ∫ θ in (-Real.pi)..Real.pi, W θ ≤ 13 / q * (K * (2 * Λ)) * X := by
    have h1 : ∫ θ in (-Real.pi)..Real.pi, W θ = ∑ k ∈ T, ∑ ρ ∈ Z k,
        (m k ρ : ℝ) * ∫ θ in (-Real.pi)..Real.pi, zeroKernel r ρ.im θ := by
      rw [hW]
      rw [intervalIntegral.integral_finsetSum fun k _ => hki k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finsetSum fun ρ _ => (hzi ρ.im).const_mul _]
      exact Finset.sum_congr rfl fun ρ _ => intervalIntegral.integral_const_mul _ _
    have h2 : ∀ k ∈ T, ∑ ρ ∈ Z k, (m k ρ : ℝ) * ∫ θ in (-Real.pi)..Real.pi, zeroKernel r ρ.im θ
        ≤ K * (2 * Λ) * X := by
      intro k hk
      refine (Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left
        (integral_zeroKernel hr hr1 ρ.im) (Nat.cast_nonneg _)).trans ?_
      rw [← Finset.sum_mul, ← hdd, ← hX]
      exact mul_le_mul_of_nonneg_right (hZT k hk).2.1 hX0
    rw [h1]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (13 / q)]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hPi : IntervalIntegrable P volume (-Real.pi) Real.pi :=
    (hi1.add hi2).add (hWi.const_mul _)
  have hfi : IntervalIntegrable (fun θ => ‖sPt r θ ^ 2 * logDeriv zetaE (sPt r θ)‖ ^ 2)
      volume (-Real.pi) Real.pi := by
    have hs : Continuous (sPt r) := by
      refine (continuous_const.sub (continuous_circleMap 0 r)).inv₀ fun θ h => ?_
      have h1 := normSq_one_sub r θ
      rw [show 1 - circleMap 0 r θ = 0 from h, map_zero] at h1
      exact (Dsq_pos (θ := θ) hr0 hr1).ne h1
    refine Continuous.intervalIntegrable (continuous_iff_continuousAt.2 fun θ => ?_) _ _
    have hhalf : 1 / 2 < (sPt r θ).re := half_lt_sPt_re hr0 hr1
    have han : AnalyticAt ℂ zetaE (sPt r θ) :=
      DifferentiableOn.analyticAt (s := {w : ℂ | 1 / 16 < w.re})
        (fun w hw => (zetaE_diffAt hw).differentiableWithinAt)
        ((isOpen_lt continuous_const continuous_re).mem_nhds (show 1 / 16 < (sPt r θ).re by
          linarith))
    have hl : ContinuousAt (logDeriv zetaE) (sPt r θ) :=
      han.deriv.continuousAt.div han.continuousAt (zetaE_ne_zero_of_RH hRH hhalf)
    exact (((hs.continuousAt.pow 2).mul (hl.comp hs.continuousAt)).norm).pow 2
  refine (intervalIntegral.integral_mono_on hπ' hfi hPi hptθ).trans ?_
  have hPv : ∫ θ in (-Real.pi)..Real.pi, P θ =
      (∫ θ in (-Real.pi)..Real.pi, 40 / (d ^ 2 + θ ^ 2)) +
      (∫ θ in (-Real.pi)..Real.pi, C0 * (2 * Λ) ^ 2 / d / (d + θ ^ 2)) +
      2 * K * (2 * Λ) * ∫ θ in (-Real.pi)..Real.pi, W θ := by
    simp only [hP]
    rw [intervalIntegral.integral_add (hi1.add hi2) (hWi.const_mul _),
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  rw [hPv]
  have h3 := mul_le_mul_of_nonneg_left hWv (show 0 ≤ 2 * K * (2 * Λ) by positivity)
  have h4 : 40 * Real.pi / d ≤ 40 * Real.pi * Λ ^ 2 / (d * q) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    have h5 : q ≤ Λ ^ 2 := hq1.trans (one_le_pow₀ hΛ1)
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 40 * Real.pi * d by positivity)
    linarith
  have h6 : C0 * (2 * Λ) ^ 2 / d * Real.pi / q = 4 * C0 * Real.pi * Λ ^ 2 / (d * q) := by
    field_simp; ring
  have h7 : 2 * K * (2 * Λ) * (13 / q * (K * (2 * Λ)) * X) = Cz * Λ ^ 2 / (d * q) := by
    rw [hX, hCz]; field_simp; ring
  have h8 : (40 * Real.pi + 4 * C0 * Real.pi + Cz) * Λ ^ 2 / (d * q) =
      40 * Real.pi * Λ ^ 2 / (d * q) + 4 * C0 * Real.pi * Λ ^ 2 / (d * q) +
        Cz * Λ ^ 2 / (d * q) := by ring
  linarith

end CoffeySmith
