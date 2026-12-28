import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Becker's question on Schwarzian and pre-Schwarzian convergence: the functions

This file defines the class `Σ`, the two weighted distances and the explicit functions
`f = 2 / U` and `f_n = 2 α_n / (exp (α_n U) - 1)`, and computes their pre-Schwarzian and
Schwarzian derivatives in the exterior of the unit disc.
-/

open Filter Topology
open scoped ENNReal

namespace BeckerSchwarzianConvergence

noncomputable section

/-- The exterior `|z| > 1` of the closed unit disc (without the point at infinity). -/
def exterior : Set ℂ := {z | 1 < ‖z‖}

/-- The class `Σ`: univalent functions in `|z| > 1` of the form `z + ∑_{k ≥ 0} b_k z^{-k}`. -/
structure IsSigma (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f exterior
  injOn : Set.InjOn f exterior
  laurent : ∃ b : ℕ → ℂ, ∀ z ∈ exterior, HasSum (fun k : ℕ => b k * (z ^ k)⁻¹) (f z - z)

/-- The pre-Schwarzian derivative `f'' / f'`. -/
def preSchwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (deriv f) z / deriv f z

/-- The Schwarzian derivative `(f'' / f')' - (f'' / f')² / 2`. -/
def schwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (preSchwarzian f) z - (preSchwarzian f z) ^ 2 / 2

/-- The supremum over `|z| > 1` of `(|z|² - 1)² |S_f(z) - S_g(z)|`, in `[0, ∞]`. -/
def schwarzianDist (f g : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ exterior, ENNReal.ofReal ((‖z‖ ^ 2 - 1) ^ 2 * ‖schwarzian f z - schwarzian g z‖)

/-- The supremum over `|z| > 1` of `(|z|² - 1) |f''(z)/f'(z) - g''(z)/g'(z)|`, in `[0, ∞]`. -/
def preSchwarzianDist (f g : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ exterior, ENNReal.ofReal ((‖z‖ ^ 2 - 1) * ‖preSchwarzian f z - preSchwarzian g z‖)

/-- `U(z) = log ((z + 1) / (z - 1))` with the principal logarithm. -/
def stripMap (z : ℂ) : ℂ := Complex.log ((z + 1) / (z - 1))

/-- The limit function `f = 2 / U`. -/
def limitMap (z : ℂ) : ℂ := 2 / stripMap z

/-- `ω_n = n + 2πi`. -/
def omega (n : ℕ) : ℂ := n + 2 * Real.pi * Complex.I

/-- `α_n = 2πi / ω_n`. -/
def alpha (n : ℕ) : ℂ := 2 * Real.pi * Complex.I / omega n

/-- The functions `f_n = 2 α_n / (exp (α_n U) - 1)`. -/
def approximant (n : ℕ) (z : ℂ) : ℂ :=
  2 * alpha n / (Complex.exp (alpha n * stripMap z) - 1)

/-! ### The constants -/

lemma omega_im (n : ℕ) : (omega n).im = 2 * Real.pi := by simp [omega]

lemma omega_re (n : ℕ) : (omega n).re = n := by simp [omega]

lemma omega_ne_zero (n : ℕ) : omega n ≠ 0 := by
  intro h
  have := omega_im n
  rw [h] at this
  simp at this

lemma alpha_mul_omega (n : ℕ) : alpha n * omega n = 2 * Real.pi * Complex.I :=
  div_mul_cancel₀ _ (omega_ne_zero n)

lemma alpha_ne_zero (n : ℕ) : alpha n ≠ 0 :=
  div_ne_zero (by simp) (omega_ne_zero n)

lemma normSq_omega (n : ℕ) : ‖omega n‖ ^ 2 = (n : ℝ) ^ 2 + 4 * Real.pi ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, omega_re, omega_im]; ring

lemma norm_alpha_sq (n : ℕ) :
    ‖alpha n‖ ^ 2 = 4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 + 4 * Real.pi ^ 2) := by
  have h : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [alpha, norm_div, div_pow, normSq_omega, h]; ring

/-- `Re α_n = 4π² / (n² + 4π²)`, which is positive. -/
lemma alpha_re (n : ℕ) :
    (alpha n).re = 4 * Real.pi ^ 2 / ((n : ℝ) ^ 2 + 4 * Real.pi ^ 2) := by
  rw [alpha, Complex.div_re, Complex.normSq_eq_norm_sq, normSq_omega, omega_re, omega_im]
  simp
  ring

lemma alpha_re_pos (n : ℕ) : 0 < (alpha n).re := by
  rw [alpha_re]
  have := Real.pi_pos
  positivity

/-! ### The exterior domain -/

lemma isOpen_exterior : IsOpen exterior := isOpen_lt continuous_const continuous_norm

lemma sub_one_ne {z : ℂ} (hz : z ∈ exterior) : z - 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h] at hz
  simp [exterior] at hz

lemma add_one_ne {z : ℂ} (hz : z ∈ exterior) : z + 1 ≠ 0 := by
  intro h
  rw [eq_neg_of_add_eq_zero_left h] at hz
  simp [exterior] at hz

lemma sq_sub_one_ne {z : ℂ} (hz : z ∈ exterior) : z ^ 2 - 1 ≠ 0 := by
  have : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  rw [this]
  exact mul_ne_zero (sub_one_ne hz) (add_one_ne hz)

/-- `Re ((z + 1) / (z - 1)) = (|z|² - 1) / |z - 1|²`. -/
lemma moebius_re (z : ℂ) : ((z + 1) / (z - 1)).re = (‖z‖ ^ 2 - 1) / ‖z - 1‖ ^ 2 := by
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← add_div,
    Complex.normSq_apply z]
  simp
  ring

lemma moebius_re_pos {z : ℂ} (hz : z ∈ exterior) : 0 < ((z + 1) / (z - 1)).re := by
  rw [moebius_re]
  have h1 : 1 < ‖z‖ := hz
  have := norm_pos_iff.mpr (sub_one_ne hz)
  have : 0 < ‖z‖ ^ 2 - 1 := by nlinarith
  positivity

lemma moebius_ne_one (z : ℂ) : (z + 1) / (z - 1) ≠ 1 := by
  by_cases h : z - 1 = 0
  · simp [h]
  · rw [Ne, div_eq_one_iff_eq h]
    intro h'
    have : (2 : ℂ) = 0 := by linear_combination h'
    simp at this

lemma moebius_inj {z w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1)
    (h : (z + 1) / (z - 1) = (w + 1) / (w - 1)) : z = w := by
  rw [div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw)] at h
  linear_combination (-1 / 2) * h

lemma stripMap_ne_zero {z : ℂ} (hz : z ∈ exterior) : stripMap z ≠ 0 := by
  intro h
  have h0 : (z + 1) / (z - 1) ≠ 0 := div_ne_zero (add_one_ne hz) (sub_one_ne hz)
  have := Complex.exp_log h0
  rw [show Complex.log ((z + 1) / (z - 1)) = 0 from h, Complex.exp_zero] at this
  exact moebius_ne_one z this.symm

/-- `U` maps the exterior into the strip `|Im ζ| < π/2`. -/
lemma abs_stripMap_im_lt {z : ℂ} (hz : z ∈ exterior) : |(stripMap z).im| < Real.pi / 2 := by
  rw [stripMap, Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (moebius_re_pos hz))

lemma hasDerivAt_stripMap {z : ℂ} (hz : z ∈ exterior) :
    HasDerivAt stripMap (-2 / (z ^ 2 - 1)) z := by
  have h1 := sub_one_ne hz
  have h2 := add_one_ne hz
  have h3 := sq_sub_one_ne hz
  have h := (((hasDerivAt_id z).add_const 1).div ((hasDerivAt_id z).sub_const 1) h1).clog
    (Or.inl (moebius_re_pos hz))
  refine h.congr_deriv ?_
  simp only [id, Pi.div_apply]
  field_simp
  ring

/-- `e^{α_n ζ} = 1` exactly for the integer multiples of `ω_n`. -/
lemma exp_alpha_eq_one_iff (n : ℕ) (ζ : ℂ) :
    Complex.exp (alpha n * ζ) = 1 ↔ ∃ k : ℤ, ζ = k * omega n := by
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  rw [← alpha_mul_omega n]
  constructor
  · intro h
    apply mul_left_cancel₀ (alpha_ne_zero n)
    rw [h]; ring
  · rintro rfl; ring

lemma int_eq_zero_of_im {n : ℕ} {ζ : ℂ} (hζ : |ζ.im| < 2 * Real.pi) {k : ℤ}
    (h : ζ = k * omega n) : k = 0 := by
  have him : ζ.im = k * (2 * Real.pi) := by
    rw [h, Complex.mul_im, omega_im]; simp
  rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at hζ
  have h1 : |(k : ℝ)| < 1 := by
    have := Real.two_pi_pos
    nlinarith
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast h1)

lemma exp_sub_one_ne {n : ℕ} {z : ℂ} (hz : z ∈ exterior) :
    Complex.exp (alpha n * stripMap z) - 1 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (exp_alpha_eq_one_iff n _).mp (sub_eq_zero.mp h)
  have h1 := abs_stripMap_im_lt hz
  have hk0 := int_eq_zero_of_im (by linarith [Real.pi_pos]) hk
  rw [hk0] at hk
  exact stripMap_ne_zero hz (by simpa using hk)

/-! ### Derivatives -/

/-- Suppose that in the exterior `f' = g ≠ 0`, `g' / g = (-2z + T) / (z² - 1)` and
`T' = (T² - 4κ²) / (2 (z² - 1))`. Then the Schwarzian derivative of `f` is
`2 (1 - κ²) / (z² - 1)²`. -/
lemma derivatives_of_ode {f g T : ℂ → ℂ} {κ : ℂ}
    (hf : ∀ z ∈ exterior, HasDerivAt f (g z) z) (hg0 : ∀ z ∈ exterior, g z ≠ 0)
    (hg : ∀ z ∈ exterior, HasDerivAt g (g z * ((-2 * z + T z) / (z ^ 2 - 1))) z)
    (hT : ∀ z ∈ exterior, HasDerivAt T ((T z ^ 2 - 4 * κ ^ 2) / (2 * (z ^ 2 - 1))) z)
    {z : ℂ} (hz : z ∈ exterior) :
    preSchwarzian f z = (-2 * z + T z) / (z ^ 2 - 1) ∧
      schwarzian f z = 2 * (1 - κ ^ 2) / (z ^ 2 - 1) ^ 2 := by
  have hpre : ∀ w ∈ exterior, preSchwarzian f w = (-2 * w + T w) / (w ^ 2 - 1) := by
    intro w hw
    have h1 : deriv f =ᶠ[𝓝 w] g := by
      filter_upwards [isOpen_exterior.mem_nhds hw] with v hv using (hf v hv).deriv
    rw [preSchwarzian, h1.deriv_eq, h1.eq_of_nhds, (hg w hw).deriv,
      mul_div_cancel_left₀ _ (hg0 w hw)]
  refine ⟨hpre z hz, ?_⟩
  have hD := sq_sub_one_ne hz
  have h2 : preSchwarzian f =ᶠ[𝓝 z] fun w => (-2 * w + T w) / (w ^ 2 - 1) := by
    filter_upwards [isOpen_exterior.mem_nhds hz] with v hv using hpre v hv
  have h3 := (((hasDerivAt_id z).const_mul (-2)).add (hT z hz)).div
    (((hasDerivAt_id z).pow 2).sub_const 1) hD
  have h4 : deriv (fun w => (-2 * w + T w) / (w ^ 2 - 1)) z = _ := h3.deriv
  rw [schwarzian, h2.deriv_eq, h4, hpre z hz]
  simp only [id, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

/-- The pre-Schwarzian and Schwarzian derivatives of `f = 2 / U`. -/
lemma limitMap_derivatives {z : ℂ} (hz : z ∈ exterior) :
    preSchwarzian limitMap z = (-2 * z + 4 / stripMap z) / (z ^ 2 - 1) ∧
      schwarzian limitMap z = 2 / (z ^ 2 - 1) ^ 2 := by
  have key := derivatives_of_ode (f := limitMap) (κ := 0)
    (g := fun z => 4 / ((z ^ 2 - 1) * stripMap z ^ 2)) (T := fun z => 4 / stripMap z)
    ?_ ?_ ?_ ?_ hz
  · simpa using key
  all_goals
    intro w hw
    have hD := sq_sub_one_ne hw
    have hU := stripMap_ne_zero hw
    have hd := hasDerivAt_stripMap hw
  · refine ((hasDerivAt_const w (2 : ℂ)).div hd hU).congr_deriv ?_
    field_simp
    ring
  · exact div_ne_zero (by norm_num) (mul_ne_zero hD (pow_ne_zero 2 hU))
  · refine ((hasDerivAt_const w (4 : ℂ)).div
      ((((hasDerivAt_id w).pow 2).sub_const 1).mul (hd.pow 2))
      (mul_ne_zero hD (pow_ne_zero 2 hU))).congr_deriv ?_
    simp only [id, Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  · refine ((hasDerivAt_const w (4 : ℂ)).div hd hU).congr_deriv ?_
    field_simp
    ring

/-- The pre-Schwarzian and Schwarzian derivatives of `f_n`. -/
lemma approximant_derivatives (n : ℕ) {z : ℂ} (hz : z ∈ exterior) :
    preSchwarzian (approximant n) z =
        (-2 * z + 2 * alpha n * (Complex.exp (alpha n * stripMap z) + 1) /
          (Complex.exp (alpha n * stripMap z) - 1)) / (z ^ 2 - 1) ∧
      schwarzian (approximant n) z = 2 * (1 - alpha n ^ 2) / (z ^ 2 - 1) ^ 2 := by
  have ha := alpha_ne_zero n
  refine derivatives_of_ode (κ := alpha n)
    (g := fun z => 4 * alpha n ^ 2 * Complex.exp (alpha n * stripMap z) /
      ((z ^ 2 - 1) * (Complex.exp (alpha n * stripMap z) - 1) ^ 2))
    (T := fun z => 2 * alpha n * (Complex.exp (alpha n * stripMap z) + 1) /
          (Complex.exp (alpha n * stripMap z) - 1)) ?_ ?_ ?_ ?_ hz
  all_goals
    intro w hw
    have hD := sq_sub_one_ne hw
    have hU := exp_sub_one_ne (n := n) hw
    have hd := ((hasDerivAt_stripMap hw).const_mul (alpha n)).cexp
    have hE := Complex.exp_ne_zero (alpha n * stripMap w)
  · refine ((hasDerivAt_const w (2 * alpha n)).div (hd.sub_const 1) hU).congr_deriv ?_
    field_simp
    ring
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) hE)
      (mul_ne_zero hD (pow_ne_zero 2 hU))
  · refine ((hd.const_mul (4 * alpha n ^ 2)).div
      ((((hasDerivAt_id w).pow 2).sub_const 1).mul ((hd.sub_const 1).pow 2))
      (mul_ne_zero hD (pow_ne_zero 2 hU))).congr_deriv ?_
    simp only [id, Pi.mul_apply, Pi.pow_apply]
    generalize Complex.exp (alpha n * stripMap w) = E at *
    field_simp
    ring
  · refine (((hd.add_const 1).const_mul (2 * alpha n)).div (hd.sub_const 1) hU).congr_deriv ?_
    generalize Complex.exp (alpha n * stripMap w) = E at *
    field_simp
    ring

/-! ### The normalisation at infinity -/

/-- If `P` is analytic at `0` with `P(0) = 0` and `P'(0) = 1`, then `1/P(u) - 1/u` has a finite
limit at `0`. -/
lemma exists_tendsto_inv_sub_inv {P : ℂ → ℂ} (hP : AnalyticAt ℂ P 0) (h0 : P 0 = 0)
    (h1 : HasDerivAt P 1 0) :
    ∃ c, Tendsto (fun u => (P u)⁻¹ - u⁻¹) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨p, hp⟩ := hP
  have hq := hp.has_fpower_series_dslope_fslope.analyticAt
  have hq0 : dslope P 0 0 = 1 := by rw [dslope_same, h1.deriv]
  have hq1 : dslope P 0 0 ≠ 0 := by rw [hq0]; exact one_ne_zero
  obtain ⟨p', hp'⟩ := hq
  have hr := hp'.has_fpower_series_dslope_fslope.analyticAt
  refine ⟨-(dslope (dslope P 0) 0 0) / dslope P 0 0, ?_⟩
  have hlim : Tendsto (fun u => -(dslope (dslope P 0) 0 u) / dslope P 0 u) (𝓝[≠] 0)
      (𝓝 (-(dslope (dslope P 0) 0 0) / dslope P 0 0)) :=
    ((hr.continuousAt.neg.div hp'.analyticAt.continuousAt hq1).tendsto).mono_left
      nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), dslope P 0 u ≠ 0 :=
    (hp'.analyticAt.continuousAt.eventually_ne hq1).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, self_mem_nhdsWithin] with u hu hu0
  have hu0 : u ≠ 0 := hu0
  have e1 : P u = u * dslope P 0 u := by
    rw [dslope_of_ne _ hu0, slope_def_field, h0, sub_zero, sub_zero]; field_simp
  have e2 : dslope (dslope P 0) 0 u = (dslope P 0 u - 1) / u := by
    rw [dslope_of_ne _ hu0, slope_def_field, hq0]; simp
  rw [e2, e1]
  field_simp
  ring

lemma inv_mem_exterior {u : ℂ} (hu : u ≠ 0) (hu1 : ‖u‖ < 1) : u⁻¹ ∈ exterior := by
  change 1 < ‖u⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hu)).mpr hu1

/-- A holomorphic function in `|z| > 1` for which `f(z) - z` has a finite limit at infinity has a
Laurent expansion `z + ∑_{k ≥ 0} b_k z^{-k}`. -/
lemma laurent_of_tendsto {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f exterior) {c : ℂ}
    (hc : Tendsto (fun u => f u⁻¹ - u⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    ∃ b : ℕ → ℂ, ∀ z ∈ exterior, HasSum (fun k : ℕ => b k * (z ^ k)⁻¹) (f z - z) := by
  set g : ℂ → ℂ := Function.update (fun u => f u⁻¹ - u⁻¹) 0 c with hg
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds 0 one_pos)]
    refine ⟨?_, continuousAt_update_same.mpr hc⟩
    have : DifferentiableOn ℂ (fun u => f u⁻¹ - u⁻¹) (Metric.ball 0 1 \ {0}) := by
      rintro u ⟨hu1, hu0⟩
      have hu0 : u ≠ 0 := hu0
      have hu : u⁻¹ ∈ exterior := inv_mem_exterior hu0 (by simpa using hu1)
      have h1 := (hf.differentiableAt (isOpen_exterior.mem_nhds hu))
      have h2 := differentiableAt_inv (𝕜 := ℂ) hu0
      exact ((h1.comp u h2).sub h2).differentiableWithinAt
    refine this.congr ?_
    rintro u ⟨_, hu0⟩
    exact Function.update_of_ne hu0 _ _
  refine ⟨fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0, fun z hz => ?_⟩
  have hz1 : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz1
  have hzb : z⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using inv_lt_one_of_one_lt₀ hz1
  have h := Complex.hasSum_taylorSeries_on_ball hgd hzb
  have e : g z⁻¹ = f z - z := by
    rw [hg, Function.update_of_ne (inv_ne_zero hz0), inv_inv]
  rw [e] at h
  refine h.congr_fun ?_
  intro k
  simp only [sub_zero, smul_eq_mul, inv_pow]
  ring

/-- `U(1/u) = log ((1 + u) / (1 - u))` for `u ≠ 0`. -/
lemma stripMap_inv {u : ℂ} (hu : u ≠ 0) :
    stripMap u⁻¹ = Complex.log ((1 + u) / (1 - u)) := by
  rw [stripMap]
  congr 1
  rw [show u⁻¹ + 1 = u⁻¹ * (1 + u) by field_simp, show u⁻¹ - 1 = u⁻¹ * (1 - u) by field_simp,
    mul_div_mul_left _ _ (inv_ne_zero hu)]

lemma analyticAt_log_moebius :
    AnalyticAt ℂ (fun u : ℂ => Complex.log ((1 + u) / (1 - u))) 0 := by
  have h : AnalyticAt ℂ (fun u : ℂ => (1 + u) / (1 - u)) 0 :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (by simp)
  exact h.clog (by simp)

lemma hasDerivAt_log_moebius :
    HasDerivAt (fun u : ℂ => Complex.log ((1 + u) / (1 - u))) 2 0 := by
  have h := (((hasDerivAt_id (0 : ℂ)).const_add 1).div
    ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by simp)).clog (by simp)
  refine h.congr_deriv ?_
  norm_num

lemma limitMap_tendsto :
    ∃ c, Tendsto (fun u => limitMap u⁻¹ - u⁻¹) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨c, hc⟩ := exists_tendsto_inv_sub_inv
    (P := fun u => Complex.log ((1 + u) / (1 - u)) / 2)
    (analyticAt_log_moebius.div analyticAt_const (by norm_num)) (by simp)
    ((hasDerivAt_log_moebius.div_const 2).congr_deriv (by norm_num))
  refine ⟨c, hc.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [limitMap, stripMap_inv hu, inv_div]

lemma approximant_tendsto (n : ℕ) :
    ∃ c, Tendsto (fun u => approximant n u⁻¹ - u⁻¹) (𝓝[≠] 0) (𝓝 c) := by
  have ha := alpha_ne_zero n
  obtain ⟨c, hc⟩ := exists_tendsto_inv_sub_inv
    (P := fun u => (Complex.exp (alpha n * Complex.log ((1 + u) / (1 - u))) - 1) / (2 * alpha n))
    (((analyticAt_const.mul analyticAt_log_moebius).cexp.sub analyticAt_const).div
      analyticAt_const (by simpa using ha)) (by simp)
    ((((hasDerivAt_log_moebius.const_mul (alpha n)).cexp.sub_const 1).div_const
      (2 * alpha n)).congr_deriv (by simp; field_simp))
  refine ⟨c, hc.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [approximant, stripMap_inv hu, inv_div]

/-! ### Membership in `Σ` -/

lemma differentiableOn_stripMap : DifferentiableOn ℂ stripMap exterior :=
  fun _ hz => (hasDerivAt_stripMap hz).differentiableAt.differentiableWithinAt

lemma exp_stripMap {z : ℂ} (hz : z ∈ exterior) :
    Complex.exp (stripMap z) = (z + 1) / (z - 1) :=
  Complex.exp_log (div_ne_zero (add_one_ne hz) (sub_one_ne hz))

lemma injOn_stripMap : Set.InjOn stripMap exterior := by
  intro z hz w hw h
  refine moebius_inj (sub_ne_zero.mp (sub_one_ne hz)) (sub_ne_zero.mp (sub_one_ne hw)) ?_
  rw [← exp_stripMap hz, ← exp_stripMap hw, h]

theorem limitMap_isSigma : IsSigma limitMap := by
  have hd : DifferentiableOn ℂ limitMap exterior :=
    (differentiableOn_const 2).div differentiableOn_stripMap fun _ hz => stripMap_ne_zero hz
  refine ⟨hd, ?_, ?_⟩
  · intro z hz w hw h
    apply injOn_stripMap hz hw
    rw [limitMap, limitMap, div_eq_div_iff (stripMap_ne_zero hz) (stripMap_ne_zero hw)] at h
    linear_combination (-1 / 2) * h
  · obtain ⟨c, hc⟩ := limitMap_tendsto
    exact laurent_of_tendsto hd hc

theorem approximant_isSigma (n : ℕ) : IsSigma (approximant n) := by
  have hd : DifferentiableOn ℂ (approximant n) exterior :=
    (differentiableOn_const _).div
      (((differentiableOn_const _).mul differentiableOn_stripMap).cexp.sub
        (differentiableOn_const _)) fun _ hz => exp_sub_one_ne hz
  refine ⟨hd, ?_, ?_⟩
  · intro z hz w hw h
    apply injOn_stripMap hz hw
    have ha := alpha_ne_zero n
    rw [approximant, approximant, div_eq_div_iff (exp_sub_one_ne hz) (exp_sub_one_ne hw)] at h
    have h1 : Complex.exp (alpha n * stripMap z) = Complex.exp (alpha n * stripMap w) := by
      have := mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) h
      linear_combination -this
    have h2 : Complex.exp (alpha n * (stripMap z - stripMap w)) = 1 := by
      rw [mul_sub, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := (exp_alpha_eq_one_iff n _).mp h2
    have h3 : |(stripMap z - stripMap w).im| < 2 * Real.pi := by
      have a := abs_lt.mp (abs_stripMap_im_lt hz)
      have b := abs_lt.mp (abs_stripMap_im_lt hw)
      rw [Complex.sub_im, abs_lt]
      constructor <;> linarith [Real.pi_pos, a.1, a.2, b.1, b.2]
    rw [int_eq_zero_of_im h3 hk] at hk
    exact sub_eq_zero.mp (by simpa using hk)
  · obtain ⟨c, hc⟩ := approximant_tendsto n
    exact laurent_of_tendsto hd hc

end

end BeckerSchwarzianConvergence
