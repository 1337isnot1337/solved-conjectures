import Conjectures.PlanarShortWindows.KernelDef
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Convex

/-! # The potential kernel: logarithmic growth

`a(x) = (2/π) log |x| + c₀ + O(1/|x|)`, from the integral formula of `KernelDef`. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows
namespace Ker

lemma D_sub_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : |D t - t| ≤ t ^ 2 := by
  have hpi := Real.pi_le_four
  rw [abs_le]
  constructor
  · by_cases h : t ≤ 1
    · have h2 := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
      have h3 : 2 * Real.sin (t / 2) ≤ D t := by
        refine Real.le_sqrt_of_sq_le ?_
        have := one_sub_cos_eq t
        nlinarith [Real.cos_le_one t]
      nlinarith [pow_pos h0 2, pow_pos h0 3]
    · nlinarith [D_nonneg t]
  · have h2 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h3 : D t ≤ t + t ^ 2 / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc (1 - Real.cos t) * (3 - Real.cos t) ≤ (t ^ 2 / 2) * (2 + t ^ 2 / 2) :=
            mul_le_mul (by linarith) (by linarith) (by linarith [Real.cos_le_one t]) (by positivity)
        _ ≤ _ := by nlinarith [pow_pos h0 2, pow_pos h0 3, mul_nonneg (pow_pos h0 3).le (by linarith : 0 ≤ 4 - t)]
    nlinarith

lemma q_sub_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : |q t - Real.exp (-t)| ≤ 3 * t ^ 2 := by
  have h2 := abs_le.1 (D_sub_le h0 h1)
  have h3 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h4 := Real.add_one_le_exp (-t)
  have h5 : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
    have h6 := Real.add_one_le_exp t
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos t)]
    nlinarith [pow_pos h0 2, pow_pos h0 3]
  have h6 := Real.cos_le_one t
  unfold q
  rw [abs_le]; constructor <;> linarith

lemma q_le_exp {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : q t ≤ Real.exp (-(t / π)) := by
  have hq := q_mul t
  have hD := D_ge h0.le h1
  have h2 : q t * (1 + D t) ≤ 1 := by
    have : 1 + D t ≤ 4 - 2 * Real.cos t - q t := by unfold q; linarith [Real.cos_le_one t]
    nlinarith [q_pos t]
  have hu : 0 < t / π := by positivity
  have hu1 : t / π ≤ 1 := (div_le_one Real.pi_pos).2 h1
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := t / π) (by rw [abs_of_pos hu]; exact hu1))).2
  have e : 2 * t / π = 2 * (t / π) := by ring
  rw [e] at hD
  rw [Real.exp_neg, le_inv_comm₀ (q_pos t) (Real.exp_pos _)]
  rw [← one_div, le_div_iff₀ (q_pos t)]
  have : Real.exp (t / π) ≤ 1 + D t := by nlinarith
  nlinarith [q_pos t]

lemma exp_le_exp' {t : ℝ} (h0 : 0 < t) : Real.exp (-t) ≤ Real.exp (-(t / π)) := by
  refine Real.exp_le_exp.2 (neg_le_neg ((div_le_self h0.le ?_)))
  linarith [Real.two_le_pi]

lemma qpow_sub {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) :
    |Real.exp (-(n * t)) - q t ^ n| ≤ 9 * n * t ^ 2 * Real.exp (-(n / π * t)) := by
  have e : Real.exp (-(n * t)) = Real.exp (-t) ^ n := by rw [← Real.exp_nat_mul]; ring_nf
  rw [e, abs_sub_comm]
  refine (abs_pow_sub_pow_le ..).trans ?_
  have hm : max |q t| |Real.exp (-t)| ≤ Real.exp (-(t / π)) := by
    rw [abs_of_pos (q_pos t), abs_of_pos (Real.exp_pos _)]
    exact max_le (q_le_exp h0 h1) (exp_le_exp' h0)
  have h3 : max |q t| |Real.exp (-t)| ^ (n - 1) ≤ 3 * Real.exp (-(n / π * t)) := by
    refine (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _).trans ?_
    rw [← Real.exp_nat_mul, Nat.cast_sub hn]
    have : ((n : ℝ) - (1 : ℕ)) * -(t / π) = t / π + -(n / π * t) := by push_cast; ring
    rw [this, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Real.exp_le_exp.2 ((div_le_one Real.pi_pos).2 h1)
    linarith [Real.exp_one_lt_d9]
  calc |q t - Real.exp (-t)| * n * max |q t| |Real.exp (-t)| ^ (n - 1)
      ≤ (3 * t ^ 2) * n * (3 * Real.exp (-(n / π * t))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (q_sub_le h0 h1) (by positivity)) h3
          (by positivity) (by positivity)
    _ = _ := by ring

lemma int_exp {r : ℝ} (hr : 0 < r) : ∫ t in (0 : ℝ)..π, Real.exp (-(r * t)) ≤ 1 / r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π)
    (f := fun t => -(1 / r) * Real.exp (-(r * t))) (f' := fun t => Real.exp (-(r * t)))
    (fun t _ => by
      have := ((((hasDerivAt_id t).const_mul r).neg).exp).const_mul (-(1 / r))
      refine this.congr_deriv ?_
      simp only [id, Pi.neg_apply]; field_simp) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h]; simp only [mul_zero, neg_zero, Real.exp_zero]
  have : 0 < 1 / r * Real.exp (-(r * π)) := by positivity
  linarith

lemma int_t_exp {r : ℝ} (hr : 0 < r) : ∫ t in (0 : ℝ)..π, t * Real.exp (-(r * t)) ≤ 1 / r ^ 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π)
    (f := fun t => -(t / r + 1 / r ^ 2) * Real.exp (-(r * t)))
    (f' := fun t => t * Real.exp (-(r * t)))
    (fun t _ => by
      have h1 := (((hasDerivAt_id t).const_mul r).neg).exp
      have h2 := (((hasDerivAt_id t).div_const r).add_const (1 / r ^ 2)).neg
      refine (h2.mul h1).congr_deriv ?_
      simp only [id, Pi.neg_apply]; field_simp; ring) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h]; simp only [mul_zero, neg_zero, Real.exp_zero]
  have : 0 < (π / r + 1 / r ^ 2) * Real.exp (-(r * π)) := by positivity
  simp only [zero_div, zero_add, mul_one]
  linarith

/-! ### The main term -/

/-- `∫₀^π (1 - e^{-zt})/t dt`, with a continuous integrand. -/
noncomputable def g (z : ℂ) (t : ℝ) : ℂ := (1 - Complex.exp (-z * t)) / t

noncomputable def Φ (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..π, g z t

lemma intble_g (z : ℂ) : IntervalIntegrable (g z) volume 0 π := by
  let F : ℝ → ℂ := fun t => Complex.exp (-z * t)
  have hF : Differentiable ℝ F := by
    intro t
    have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-z * w)) (Complex.exp (-z * t) * (-z * 1)) (t : ℂ) :=
      ((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp
    exact h1.comp_ofReal.differentiableAt
  have hc : Continuous fun t => -dslope F 0 t := by
    refine (continuous_iff_continuousAt.2 fun t => ?_).neg
    by_cases h : t = 0
    · subst h; exact continuousAt_dslope_same.2 (hF 0)
    · exact (continuousAt_dslope_of_ne h).2 (hF t).continuousAt
  refine (hc.intervalIntegrable 0 π).congr ?_
  intro t ht
  rw [uIoc_of_le Real.pi_pos.le] at ht
  have h0 : t ≠ 0 := ht.1.ne'
  change -dslope F 0 t = g z t
  rw [dslope_of_ne _ h0, slope_def_module, g]
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, Complex.real_smul,
    Complex.ofReal_inv]
  ring

lemma deriv_Φ {z : ℂ} (hz : z ≠ 0) : HasDerivAt Φ ((1 - Complex.exp (-z * π)) / z) z := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := π) (F := g) (F' := fun z t => Complex.exp (-z * t)) (x₀ := z)
    (s := Metric.ball z 1) (bound := fun _ => Real.exp ((‖z‖ + 1) * π))
    (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => by
      have := (intble_g w).1.aestronglyMeasurable
      rwa [uIoc_of_le Real.pi_pos.le])
    (intble_g z) (by fun_prop)
    (ae_of_all _ fun t ht w hw => by
      rw [uIoc_of_le Real.pi_pos.le] at ht
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      have h1 : ‖w‖ ≤ ‖z‖ + 1 := by
        have := norm_sub_norm_le w z
        rw [Metric.mem_ball, dist_eq_norm] at hw; linarith
      exact mul_le_mul h1 ht.2 ht.1.le (by positivity))
    intervalIntegrable_const
    (ae_of_all _ fun t ht w _ => by
      rw [uIoc_of_le Real.pi_pos.le] at ht
      have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have h1 := (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp.const_sub 1).div_const (t : ℂ)
      refine h1.congr_deriv ?_
      simp only [id, Pi.neg_apply]; field_simp)).2
  refine h.congr_deriv ?_
  rw [integral_exp_mul_complex (neg_ne_zero.2 hz)]
  simp; field_simp; ring

/-- `Φ(z) - log z` varies by at most `e^{-πn}` along horizontal and vertical moves of size `n`. -/
lemma Φ_log_near {n : ℝ} (hn : 1 ≤ n) {z w : ℂ} (hz : n ≤ z.re) (hw : n ≤ w.re) :
    ‖(Φ w - Complex.log w) - (Φ z - Complex.log z)‖ ≤ Real.exp (-(π * n)) / n * ‖w - z‖ := by
  have hpos : ∀ x ∈ {z : ℂ | n ≤ z.re}, 0 < x.re := fun x hx =>
    lt_of_lt_of_le (by linarith) (show n ≤ x.re from hx)
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := {z : ℂ | n ≤ z.re})
    (f := fun z => Φ z - Complex.log z) (f' := fun z => -Complex.exp (-z * π) / z)
    (fun x hx => ?_) (fun x hx => ?_) (convex_halfSpace_re_ge n) hz hw
  · have h0 : x ≠ 0 := by rintro rfl; simpa using hpos 0 hx
    have h1 := (deriv_Φ h0).sub (Complex.hasDerivAt_log (Or.inl (hpos x hx)))
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    field_simp; ring
  · have h1 : n ≤ x.re := hx
    rw [norm_div, norm_neg, Complex.norm_exp]
    refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) (by linarith)
      (h1.trans (Complex.re_le_norm x))
    simp; nlinarith [Real.pi_pos]

lemma Φ_limit : ∃ G : ℂ, ∀ n : ℕ, 1 ≤ n → ‖(Φ n - Complex.log n) - G‖ ≤ 2 * Real.exp (-n) := by
  let u : ℕ → ℂ := fun n => Φ ((n + 1 : ℕ) : ℂ) - Complex.log ((n + 1 : ℕ) : ℂ)
  have hr : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hu : ∀ n, dist (u n) (u (n + 1)) ≤ Real.exp (-1) * Real.exp (-1) ^ n := by
    intro n
    have h := Φ_log_near (n := (n + 1 : ℕ)) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      (z := ((n + 1 : ℕ) : ℂ)) (w := ((n + 1 + 1 : ℕ) : ℂ)) (by simp) (by simp)
    rw [dist_comm, dist_eq_norm]
    refine h.trans ?_
    have e1 : ‖((n + 1 + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ)‖ = 1 := by push_cast; simp
    rw [e1, mul_one, ← Real.exp_nat_mul, ← Real.exp_add]
    have h3 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (div_le_self (Real.exp_pos _).le h3).trans (Real.exp_le_exp.2 ?_)
    push_cast at h3 ⊢
    nlinarith [Real.two_le_pi]
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by linarith) hu)
  refine ⟨G, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := dist_le_of_le_geometric_of_tendsto _ _ (by linarith) hu hG m
  rw [dist_eq_norm] at h
  refine h.trans ?_
  have e : Real.exp (-1) * Real.exp (-1) ^ m = Real.exp (-((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [e, div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (-((m + 1 : ℕ) : ℝ))]

/-- The regular part of `1/D`. -/
noncomputable def B (t : ℝ) : ℝ := 1 / D t - 1 / t

lemma B_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : |B t| ≤ 2 := by
  have hD := D_pos h0 h1
  have h2 := D_ge h0.le h1
  have h3 := D_sub_le h0 h1
  rw [B, div_sub_div _ _ hD.ne' h0.ne', abs_div, abs_of_pos (mul_pos hD h0), div_le_iff₀ (mul_pos hD h0)]
  rw [show 1 * t - D t * 1 = -(D t - t) by ring, abs_neg]
  refine h3.trans ?_
  have : t / 2 ≤ 2 * t / π := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith [Real.pi_le_four]
  nlinarith

lemma measurable_B : Measurable B := by
  have := continuous_D.measurable
  unfold B; fun_prop

/-- The pointwise comparison of the integrand with the main term. -/
lemma f_sub {n : ℕ} (hn : 1 ≤ n) (y : ℤ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) :
    |f n y t - ((g (n + y * Complex.I) t).re + B t)| ≤
      2 * Real.exp (-(n * t)) + 18 * n * (t * Real.exp (-(n / π * t))) := by
  have hD := D_pos h0 h1
  have e1 : (g (n + y * Complex.I) t).re = (1 - Real.exp (-(n * t)) * Real.cos (y * t)) / t := by
    have : -((n : ℂ) + y * Complex.I) * t = ((-(n * t) : ℝ) : ℂ) + ((-(y * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [g, this, Complex.div_ofReal_re, Complex.sub_re, Complex.exp_re]
    simp [Real.cos_neg]
  have e2 : f n y t - ((g (n + y * Complex.I) t).re + B t) =
      -(B t * (Real.exp (-(n * t)) * Real.cos (y * t))) +
      (Real.exp (-(n * t)) - q t ^ n) * Real.cos (y * t) / D t := by
    rw [e1, f, B]; field_simp; ring
  rw [e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := B_le h0 h1
    have h3 := Real.abs_cos_le_one (y * t)
    calc |B t| * (Real.exp (-(n * t)) * |Real.cos (y * t)|)
        ≤ 2 * (Real.exp (-(n * t)) * 1) := by gcongr
      _ = _ := by ring
  · rw [abs_div, abs_mul, abs_of_pos hD, div_le_iff₀ hD]
    have h3 := Real.abs_cos_le_one (y * t)
    have h4 := qpow_sub hn h0 h1
    have h5 : t ≤ 2 * D t := by
      have := D_ge h0.le h1
      have h6 : t / 2 ≤ 2 * t / π := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith [Real.pi_le_four]
      linarith
    calc |Real.exp (-(n * t)) - q t ^ n| * |Real.cos (y * t)|
        ≤ 9 * n * t ^ 2 * Real.exp (-(n / π * t)) * 1 := by gcongr
      _ = 9 * n * t * Real.exp (-(n / π * t)) * t := by ring
      _ ≤ 9 * n * t * Real.exp (-(n / π * t)) * (2 * D t) := by gcongr
      _ = _ := by ring

lemma a_asymp_aux : ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ n →
    |a (n, y) - (2 / π * Real.log (nm (n, y)) + c)| ≤ 400 / n := by
  obtain ⟨G, hG⟩ := Φ_limit
  have hBi : IntervalIntegrable B volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    refine Measure.integrableOn_of_bounded (M := 2) (by simp) measurable_B.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => B_le ht.1 ht.2)
  refine ⟨2 / π * (G.re + ∫ t in (0 : ℝ)..π, B t), fun n hn y hy => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set z : ℂ := n + y * Complex.I with hz
  have hzre : z.re = n := by simp [hz]
  have hnorm : ‖z‖ = nm (n, y) := by
    rw [Complex.norm_def, Complex.normSq_apply, nm]
    simp [hz]; ring_nf
  have hgre : IntervalIntegrable (fun t => (g z t).re) volume 0 π :=
    ⟨(intble_g z).1.re, (intble_g z).2.re⟩
  have e0 : ∫ t in (0 : ℝ)..π, (g z t).re = (Φ z).re :=
    Complex.reCLM.intervalIntegral_comp_comm (intble_g z)
  -- first error
  have h1 : |(∫ t in (0 : ℝ)..π, f n y t) - ((Φ z).re + ∫ t in (0 : ℝ)..π, B t)| ≤ 2 / n + 18 * π ^ 2 / n := by
    rw [← e0, ← intervalIntegral.integral_add hgre hBi, ← intervalIntegral.integral_sub
      (intble_f _ _) (hgre.add hBi)]
    have hbi : IntervalIntegrable (fun t : ℝ => 2 * Real.exp (-(n * t)) +
        18 * n * (t * Real.exp (-(n / π * t)))) volume 0 π :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 := intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
      (f := fun t => f n y t - ((g z t).re + B t))
      (ae_of_all _ fun t ht => f_sub hn y ht.1 ht.2) hbi
    rw [Real.norm_eq_abs] at h2
    refine h2.trans ?_
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have h3 := int_exp hn0
    have h4 := int_t_exp (r := n / π) (by positivity)
    refine add_le_add ?_ ?_
    · rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    · refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
      field_simp
  -- second error
  have h2 : |(Φ z).re - Real.log (nm (n, y)) - G.re| ≤ 3 / n := by
    have h3 := Φ_log_near hn1 (z := (n : ℂ)) (w := z) (by simp) (by rw [hzre])
    have h4 := hG n hn
    have e3 : ‖z - n‖ = |(y : ℝ)| := by rw [hz]; simp
    rw [e3] at h3
    have h5 : Real.exp (-(π * n)) / n * |(y : ℝ)| ≤ Real.exp (-n) := by
      calc Real.exp (-(π * n)) / n * |(y : ℝ)| ≤ Real.exp (-(π * n)) / n * n := by gcongr
        _ = Real.exp (-(π * n)) := by field_simp
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [Real.two_le_pi])
    have h6 : Real.exp (-(n : ℝ)) ≤ 1 / n := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hn0 (by linarith [Real.add_one_le_exp (n : ℝ)])
    have h7 : ‖Φ z - Complex.log z - G‖ ≤ 3 / n := by
      calc ‖Φ z - Complex.log z - G‖ = ‖((Φ z - Complex.log z) - (Φ n - Complex.log n)) +
            ((Φ n - Complex.log n) - G)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ 1 / n + 2 * (1 / n) := by linarith
        _ = _ := by ring
    have h8 := (Complex.abs_re_le_norm _).trans h7
    rwa [Complex.sub_re, Complex.sub_re, Complex.log_re, hnorm] at h8
  have e4 : a (n, y) = 2 / π * ∫ t in (0 : ℝ)..π, f n y t := by simp [a]
  rw [e4, show ∀ I L g b : ℝ, 2 / π * I - (2 / π * L + 2 / π * (g + b)) = 2 / π * (I - (L + g + b)) by
    intros; ring, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  have h9 : |(∫ t in (0 : ℝ)..π, f n y t) - (Real.log (nm (n, y)) + G.re + ∫ t in (0 : ℝ)..π, B t)| ≤
      2 / n + 18 * π ^ 2 / n + 3 / n := by
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans ?_
  have hp := Real.pi_pos
  have hp2 := Real.two_le_pi
  have hp4 := Real.pi_le_four
  rw [show 2 / π * (2 / n + 18 * π ^ 2 / n + 3 / n) = (10 / π + 36 * π) / n by field_simp; ring]
  refine div_le_div_of_nonneg_right ?_ hn0.le
  have : 10 / π ≤ 5 := by rw [div_le_iff₀ hp]; linarith
  linarith

end Ker

lemma nm_nonneg (x : Site) : 0 ≤ nm x := Real.sqrt_nonneg _

lemma nm_sq (x : Site) : nm x ^ 2 = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)

/-- **The potential kernel of the planar simple random walk** (Lawler and Limic, Theorem 4.4.4,
with the weaker error `O(1/|x|)`). -/
theorem exists_kernel : ∃ (a : Site → ℝ) (c₀ C : ℝ), a 0 = 0 ∧ (∀ x, 0 ≤ a x) ∧
    (∀ x, a (-x) = a x) ∧
    (∀ x, avg (fun e => a (x + vec e)) = a x + if x = 0 then 1 else 0) ∧
    ∀ x, x ≠ 0 → |a x - (2 / π * Real.log (nm x) + c₀)| ≤ C / nm x := by
  obtain ⟨c, hc⟩ := Ker.a_asymp_aux
  refine ⟨Ker.a, c, 800, Ker.a_zero, Ker.a_nonneg, fun x => ?_, Ker.a_lap, ?_⟩
  · change Ker.a (-x.1, -x.2) = Ker.a (x.1, x.2); simp
  -- reduce to `0 ≤ |y| ≤ x`
  have key : ∀ n : ℕ, ∀ y : ℤ, |y| ≤ n → ((n : ℤ), y) ≠ (0 : Site) →
      |Ker.a (n, y) - (2 / π * Real.log (nm (n, y)) + c)| ≤ 800 / nm (n, y) := by
    intro n y hy h0
    have hn : 1 ≤ n := by
      by_contra h
      have h1 : n = 0 := by omega
      subst h1
      have : y = 0 := by simpa using hy
      subst this; exact h0 rfl
    have hy' : |(y : ℝ)| ≤ n := by exact_mod_cast hy
    refine (hc n hn y hy').trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : nm (n, y) ≤ 2 * n := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := sq_le_sq' (abs_le.1 hy').1 (abs_le.1 hy').2
      push_cast; nlinarith
    have h2 : 0 < nm (n, y) := Real.sqrt_pos.2 (by push_cast; positivity)
    rw [div_le_div_iff₀ hn0 h2]; linarith
  have nsw : ∀ u v : ℤ, nm (u, v) = nm (v, u) := fun u v => by simp only [nm]; rw [add_comm]
  have nn1 : ∀ u v : ℤ, nm (-u, v) = nm (u, v) := fun u v => by simp [nm]
  have key2 : ∀ x y : ℤ, |y| ≤ |x| → (x, y) ≠ (0 : Site) →
      |Ker.a (x, y) - (2 / π * Real.log (nm (x, y)) + c)| ≤ 800 / nm (x, y) := by
    intro x y hy h0
    obtain ⟨n, h | h⟩ := x.eq_nat_or_neg
    · subst h; exact key n y (by simpa using hy) h0
    · subst h
      rw [Ker.a_neg_fst, nn1]
      refine key n y (by simpa using hy) fun h => h0 ?_
      rw [Prod.mk_eq_zero] at h ⊢; exact ⟨by simpa using h.1, h.2⟩
  rintro ⟨x, y⟩ h0
  rcases le_total |y| |x| with h | h
  · exact key2 x y h h0
  · rw [Ker.a_swap, nsw]
    exact key2 y x h fun h => h0 (by rw [Prod.mk_eq_zero] at h ⊢; exact ⟨h.2, h.1⟩)

end PlanarShortWindows
