import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The primitive of a univalent function need not be normal

D. Campbell asked (Problem 6.80 in Hayman and Lingham, *Research Problems in Function Theory*)
whether the primitive `∫₀ᶻ f(t) dt` of a univalent analytic function `f` in the unit disc must be
a normal function. The answer is no. With principal powers, the function

`f z = b (1 - z)^(-1 - b) - (b + i/2) (1 - z)^(-1 - b - i/2)`, where `b = 1/20`,

is analytic, injective and zero-free in the half-plane `Re z < 1`, and its primitive is not normal
in the unit disc. The normalised function `(f - f 0) / f' 0` gives the same answer in the class `S`.

An analytic function `g` in the unit disc is called normal here when
`(1 - |z|²) |g' z| / (1 + |g z|²)` is bounded in the disc. By a theorem of Lehto and Virtanen this
is equivalent to the definition by normal families; that equivalence is neither used nor proved.
-/

namespace CampbellPrimitiveUnivalent

open Complex Set Filter Topology Metric

/-- The normality condition of Lehto and Virtanen in the unit disc:
`(1 - |z|²) |g' z| / (1 + |g z|²)` is bounded. It is meant for functions analytic in the disc. -/
def IsNormalOnDisc (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv g z‖ / (1 + ‖g z‖ ^ 2) ≤ C

/-- The primitive `∫₀ᶻ h(t) dt`, integrated along the segment from `0` to `z`. -/
noncomputable def primitive (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ∫ t in (0 : ℝ)..1, h (t * z)

/-- The class `S`: analytic and injective in the unit disc, with `h 0 = 0` and `h' 0 = 1`. -/
def IsClassS (h : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ h (ball 0 1) ∧ InjOn h (ball 0 1) ∧ h 0 = 0 ∧ deriv h 0 = 1

/-- The constant `b + iκ` with `b = 1/20` and `κ = 1/2`. -/
noncomputable def c : ℂ := 1 / 20 + I / 2

/-- The univalent function of the counterexample. -/
noncomputable def f (z : ℂ) : ℂ :=
  1 / 20 * (1 - z) ^ (-1 - 1 / 20 : ℂ) - (1 / 20 + I / 2) * (1 - z) ^ (-1 - 1 / 20 - I / 2 : ℂ)

/-- The closed form of the primitive of `f`. -/
noncomputable def g (z : ℂ) : ℂ :=
  (1 - z) ^ (-(1 / 20) : ℂ) - (1 - z) ^ (-(1 / 20) - I / 2 : ℂ)

/-! ### Derivatives -/

lemma one_sub_mem_slitPlane {z : ℂ} (hz : z.re < 1) : 1 - z ∈ slitPlane :=
  Or.inl (by simpa using hz)

lemma hasDerivAt_pow (a : ℂ) {z : ℂ} (hz : z.re < 1) :
    HasDerivAt (fun z : ℂ => (1 - z) ^ a) (-a * (1 - z) ^ (a - 1)) z := by
  have h := ((hasDerivAt_id z).const_sub 1).cpow_const (c := a) (one_sub_mem_slitPlane hz)
  exact h.congr_deriv (by simp only [id]; ring)

lemma hasDerivAt_g {z : ℂ} (hz : z.re < 1) : HasDerivAt g (f z) z := by
  refine ((hasDerivAt_pow (-(1 / 20)) hz).sub
    (hasDerivAt_pow (-(1 / 20) - I / 2) hz)).congr_deriv ?_
  rw [f, show (-(1 / 20) - 1 : ℂ) = -1 - 1 / 20 by ring,
    show (-(1 / 20) - I / 2 - 1 : ℂ) = -1 - 1 / 20 - I / 2 by ring]
  ring

lemma differentiableAt_f {z : ℂ} (hz : z.re < 1) : DifferentiableAt ℂ f z :=
  (((hasDerivAt_pow _ hz).const_mul _).sub ((hasDerivAt_pow _ hz).const_mul _)).differentiableAt

lemma isOpen_halfPlane : IsOpen {z : ℂ | z.re < 1} := isOpen_lt continuous_re continuous_const

lemma ball_subset_halfPlane : ball (0 : ℂ) 1 ⊆ {z : ℂ | z.re < 1} := fun z hz =>
  (re_le_norm z).trans_lt (by simpa using hz)

theorem analyticOnNhd_f : AnalyticOnNhd ℂ f {z : ℂ | z.re < 1} :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (differentiableAt_f hz).differentiableWithinAt)
    isOpen_halfPlane

lemma g_zero : g 0 = 0 := by simp [g]

lemma f_zero : f 0 = -(I / 2) := by simp [f]

lemma deriv_f_zero : deriv f 0 = 1 / 4 - 11 / 20 * I := by
  have hz : (0 : ℂ).re < 1 := by simp
  have h := ((hasDerivAt_pow (-1 - 1 / 20) hz).const_mul (1 / 20 : ℂ)).sub
    ((hasDerivAt_pow (-1 - 1 / 20 - I / 2) hz).const_mul (1 / 20 + I / 2))
  refine h.deriv.trans ?_
  simp only [sub_zero, one_cpow]
  linear_combination (-1 / 4 : ℂ) * I_sq

lemma deriv_f_zero_ne : deriv f 0 ≠ 0 := by
  rw [deriv_f_zero]
  intro h
  have := congrArg re h
  norm_num at this

/-! ### The exponential coordinate -/

lemma exp_cpow {s : ℂ} (h1 : -(Real.pi / 2) < s.im) (h2 : s.im < Real.pi / 2) (a : ℂ) :
    exp s ^ a = exp (s * a) := by
  rw [cpow_def_of_ne_zero (exp_ne_zero s), log_exp] <;> linarith [Real.pi_pos]

/-- The strip `|Im s| < π / 2`. -/
def strip : Set ℂ := {s | -(Real.pi / 2) < s.im} ∩ {s | s.im < Real.pi / 2}

lemma convex_strip : Convex ℝ strip := (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)

/-- The term `β e^{iκs}` with `β = b / (b + iκ)`. -/
noncomputable def u (s : ℂ) : ℂ := 1 / 20 / c * exp (I / 2 * s)

/-- The function `Λ` with `f (1 - e^s) = -(b + iκ) e^{-Λ s}` in the strip. -/
noncomputable def L (s : ℂ) : ℂ := (1 + c) * s - log (1 - u s)

lemma half_le_norm_c : 1 / 2 ≤ ‖c‖ := by
  have h := abs_im_le_norm c
  have h2 : c.im = 1 / 2 := by norm_num [c]
  rw [h2] at h
  exact (le_abs_self _).trans h

lemma c_ne_zero : c ≠ 0 := norm_pos_iff.1 (by linarith [half_le_norm_c])

lemma norm_c_le : ‖c‖ ≤ 51 / 100 := by
  rw [← abs_of_nonneg (norm_nonneg c), ← abs_of_nonneg (show (0 : ℝ) ≤ 51 / 100 by norm_num),
    ← sq_le_sq, ← normSq_eq_norm_sq, normSq_apply]
  norm_num [c]

lemma norm_u_le {s : ℂ} (hs : s ∈ strip) : ‖u s‖ ≤ 272 / 1000 := by
  have h1 : -(Real.pi / 2) < s.im := hs.1
  have he : ‖exp (I / 2 * s)‖ ≤ 272 / 100 := by
    rw [norm_exp]
    have : (I / 2 * s).re ≤ 1 := by
      have : (I / 2 * s).re = -s.im / 2 := by simp [mul_re]; ring
      rw [this]
      linarith [Real.pi_lt_four]
    exact (Real.exp_le_exp.2 this).trans (by linarith [Real.exp_one_lt_d9])
  have hb : ‖(1 / 20 / c : ℂ)‖ ≤ 1 / 10 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 c_ne_zero)]
    norm_num
    linarith [half_le_norm_c]
  rw [u, norm_mul]
  calc _ ≤ (1 / 10 : ℝ) * (272 / 100) := by gcongr
    _ = _ := by norm_num

lemma norm_one_sub_u {s : ℂ} (hs : s ∈ strip) : 728 / 1000 ≤ ‖1 - u s‖ := by
  have := norm_sub_norm_le 1 (u s)
  rw [norm_one] at this
  linarith [norm_u_le hs]

lemma one_sub_u_ne {s : ℂ} (hs : s ∈ strip) : 1 - u s ≠ 0 :=
  norm_pos_iff.1 (by linarith [norm_one_sub_u hs])

lemma one_sub_u_mem {s : ℂ} (hs : s ∈ strip) : 1 - u s ∈ slitPlane := by
  refine Or.inl ?_
  have := re_le_norm (u s)
  simp only [sub_re, one_re]
  linarith [norm_u_le hs]

lemma f_one_sub_exp {s : ℂ} (hs : s ∈ strip) : f (1 - exp s) = -c * exp (-L s) := by
  have h1 : exp (-L s) = exp (-(1 + c) * s) * (1 - u s) := by
    rw [L, show -((1 + c) * s - log (1 - u s)) = -(1 + c) * s + log (1 - u s) by ring, exp_add,
      exp_log (one_sub_u_ne hs)]
  have h2 : exp (s * (-1 - 1 / 20)) = exp (-(1 + c) * s) * exp (I / 2 * s) := by
    rw [← exp_add]; congr 1; rw [c]; ring
  have h3 : exp (s * (-1 - 1 / 20 - I / 2)) = exp (-(1 + c) * s) := by
    congr 1; rw [c]; ring
  rw [f, sub_sub_cancel, exp_cpow hs.1 hs.2, exp_cpow hs.1 hs.2, h1, h2, h3, u,
    show (1 / 20 + I / 2 : ℂ) = c from rfl]
  field_simp [c_ne_zero]
  ring

/-- `Λ - id` is Lipschitz with constant `7/10` in the strip. -/
lemma norm_L_sub_le {s t : ℂ} (hs : s ∈ strip) (ht : t ∈ strip) :
    ‖(L s - s) - (L t - t)‖ ≤ 7 / 10 * ‖s - t‖ := by
  have hd : ∀ x ∈ strip, HasDerivWithinAt (fun s => L s - s)
      (c + I / 2 * u x / (1 - u x)) strip x := by
    intro x hx
    have hu : HasDerivAt u (I / 2 * u x) x := by
      have := (((hasDerivAt_id x).const_mul (I / 2)).cexp).const_mul (1 / 20 / c)
      exact this.congr_deriv (by simp only [u, id]; ring)
    have h := (((hasDerivAt_id x).const_mul (1 + c)).sub
      ((hu.const_sub 1).clog (one_sub_u_mem hx))).sub (hasDerivAt_id x)
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  refine convex_strip.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun x hx => ?_) ht hs
  have h1 := norm_u_le hx
  have h2 := norm_one_sub_u hx
  have h3 : ‖I / 2 * u x / (1 - u x)‖ ≤ 19 / 100 := by
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul]
    norm_num
    linarith
  linarith [norm_add_le c (I / 2 * u x / (1 - u x)), norm_c_le]

lemma injOn_strip {s t : ℂ} (hs : s ∈ strip) (ht : t ∈ strip)
    (h : f (1 - exp s) = f (1 - exp t)) : s = t := by
  rw [f_one_sub_exp hs, f_one_sub_exp ht] at h
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (neg_ne_zero.2 c_ne_zero) h)
  have hL := norm_L_sub_le ht hs
  have e : (L t - t) - (L s - s) = (s - t) + m * (2 * Real.pi * I) := by
    linear_combination hm
  rw [e, norm_sub_rev t s] at hL
  set d := s - t with hd
  have him : |d.im| < Real.pi := by
    have := hs.1; have := hs.2; have := ht.1; have := ht.2
    simp only [mem_ofPred_eq] at *
    rw [hd, sub_im, abs_lt]
    constructor <;> linarith
  by_contra hne
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have key : ‖d‖ ≤ ‖d + m * (2 * Real.pi * I)‖ := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have h2 : |d.im| ≤ |d.im + m * (2 * Real.pi)| := by
      have h3 := abs_sub_abs_le_abs_sub ((m : ℝ) * (2 * Real.pi)) (-d.im)
      rw [abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, sub_neg_eq_add, add_comm _ d.im] at h3
      nlinarith [Real.pi_pos]
    rw [← abs_of_nonneg (norm_nonneg d), ← abs_of_nonneg (norm_nonneg (d + _)), ← sq_le_sq,
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    have h4 := sq_le_sq.2 h2
    simp
    nlinarith
  linarith

lemma exists_strip {z : ℂ} (hz : z.re < 1) : ∃ s ∈ strip, 1 - exp s = z := by
  have h0 : 0 < (1 - z).re := by simpa using hz
  have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h0))
  refine ⟨log (1 - z), ⟨by simpa [log_im] using h.1, by simpa [log_im] using h.2⟩, ?_⟩
  rw [exp_log (slitPlane_ne_zero (one_sub_mem_slitPlane hz))]
  ring

/-- The function `f` is univalent in the half-plane `Re z < 1`. -/
theorem injOn_f : InjOn f {z : ℂ | z.re < 1} := by
  intro z hz w hw h
  obtain ⟨s, hs, rfl⟩ := exists_strip hz
  obtain ⟨t, ht, rfl⟩ := exists_strip hw
  rw [injOn_strip hs ht h]

/-- The function `f` has no zeros in the half-plane `Re z < 1`. -/
theorem f_ne_zero {z : ℂ} (hz : z.re < 1) : f z ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := exists_strip hz
  rw [f_one_sub_exp hs]
  exact mul_ne_zero (neg_ne_zero.2 c_ne_zero) (exp_ne_zero _)

/-! ### Failure of normality -/

/-- The point `zₙ = 1 - e^{-4πn}`. -/
noncomputable def pt (n : ℕ) : ℝ := 1 - Real.exp (-(4 * Real.pi * n))

lemma pt_mem {n : ℕ} (hn : 1 ≤ n) : (pt n : ℂ) ∈ ball (0 : ℂ) 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.exp (-(4 * Real.pi * n)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have h2 := Real.exp_pos (-(4 * Real.pi * n))
  rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt, pt]
  constructor <;> linarith

lemma pt_pow (n : ℕ) (a : ℂ) : (1 - (pt n : ℂ)) ^ a = exp (-(4 * Real.pi * n) * a) := by
  rw [show (1 - (pt n : ℂ)) = exp (-(4 * Real.pi * n)) by rw [pt]; push_cast; ring]
  have h : (-(4 * Real.pi * n) : ℂ).im = 0 := by
    rw [show (-(4 * Real.pi * n) : ℂ) = ((-(4 * Real.pi * n) : ℝ) : ℂ) by push_cast; ring,
      ofReal_im]
  exact exp_cpow (by rw [h]; linarith [Real.pi_pos]) (by rw [h]; linarith [Real.pi_pos]) a

lemma pt_pow_sub (n : ℕ) (a : ℂ) : (1 - (pt n : ℂ)) ^ (a - I / 2) = (1 - (pt n : ℂ)) ^ a := by
  rw [pt_pow, pt_pow, exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- The primitive `g` vanishes at the points `zₙ`. -/
lemma g_pt (n : ℕ) : g (pt n) = 0 := by rw [g, pt_pow_sub, sub_self]

lemma norm_f_pt (n : ℕ) :
    ‖f (pt n)‖ = 1 / 2 * Real.exp (4 * Real.pi * n * (1 + 1 / 20)) := by
  rw [f, pt_pow_sub, pt_pow, ← sub_mul, norm_mul, norm_exp,
    show (1 / 20 - (1 / 20 + I / 2) : ℂ) = -(I / 2) by ring]
  congr 1
  · simp
  · rw [show (-(4 * Real.pi * n) * (-1 - 1 / 20) : ℂ) =
      ((4 * Real.pi * n * (1 + 1 / 20) : ℝ) : ℂ) by push_cast; ring, ofReal_re]

/-- The lower bound `(1 - zₙ²) |f zₙ| ≥ e^{πn/5} / 2`. -/
lemma growth {n : ℕ} (hn : 1 ≤ n) :
    1 / 2 * Real.exp (Real.pi * n / 5) ≤ (1 - ‖(pt n : ℂ)‖ ^ 2) * ‖f (pt n)‖ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.exp (-(4 * Real.pi * n)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have h2 := Real.exp_pos (-(4 * Real.pi * n))
  have h3 : Real.exp (-(4 * Real.pi * n)) ≤ 1 - ‖(pt n : ℂ)‖ ^ 2 := by
    rw [norm_real, Real.norm_eq_abs, sq_abs, pt]
    nlinarith
  have h4 : Real.exp (Real.pi * n / 5) =
      Real.exp (-(4 * Real.pi * n)) * Real.exp (4 * Real.pi * n * (1 + 1 / 20)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [norm_f_pt, h4]
  have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (4 * Real.pi * n * (1 + 1 / 20))).le
  linarith

lemma tendsto_growth : Tendsto (fun n : ℕ => 1 / 2 * Real.exp (Real.pi * n / 5)) atTop atTop := by
  refine Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp ?_)
  exact (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos).atTop_div_const (by norm_num)

/-- If `G` is bounded at the points `zₙ` while `(1 - zₙ²) |G' zₙ|` is at least
`A e^{πn/5} / 2 - B` with `A > 0`, then `G` is not normal. -/
lemma not_normal_of_growth {G : ℂ → ℂ} {A B M : ℝ} (hA : 0 < A)
    (hM : ∀ n : ℕ, 1 ≤ n → ‖G (pt n)‖ ≤ M)
    (hG : ∀ n : ℕ, 1 ≤ n → A * (1 / 2 * Real.exp (Real.pi * n / 5)) - B ≤
      (1 - ‖(pt n : ℂ)‖ ^ 2) * ‖deriv G (pt n)‖) : ¬ IsNormalOnDisc G := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn, h1⟩ := ((tendsto_growth.const_mul_atTop hA).eventually_gt_atTop
    (|C| * (1 + M ^ 2) + B)).and (eventually_ge_atTop 1) |>.exists
  have h2 := hC _ (pt_mem h1)
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : ‖G (pt n)‖ ^ 2 ≤ M ^ 2 := by have := hM n h1; gcongr
  have h4 : C * (1 + ‖G (pt n)‖ ^ 2) ≤ |C| * (1 + M ^ 2) := by
    gcongr
    exact le_abs_self C
  linarith [hG n h1]

/-- The integral along the segment agrees with any analytic primitive that vanishes at `0`. -/
lemma primitive_eq {F G : ℂ → ℂ} (hF : ContinuousOn F (ball 0 1))
    (hG : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G (F z) z) (h0 : G 0 = 0) :
    EqOn (primitive F) G (ball 0 1) := by
  intro z hz
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 0 + t • z ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff] at hz ⊢
    rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (f := G) (f' := F) (z₀ := 0)
    (z₁ := z)
    (hF.comp (by fun_prop) hmem) (fun t ht => hG _ (hmem t ht))
  simpa [primitive, h0] using h

lemma primitive_deriv {F G : ℂ → ℂ} (hF : ContinuousOn F (ball 0 1))
    (hG : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G (F z) z) (h0 : G 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : HasDerivAt (primitive F) (F z) z :=
  (hG z hz).congr_of_eventuallyEq
    ((primitive_eq hF hG h0).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))

lemma continuousOn_f : ContinuousOn f (ball 0 1) :=
  analyticOnNhd_f.continuousOn.mono ball_subset_halfPlane

/-- In the unit disc `∫₀ᶻ f(t) dt = (1 - z)^(-1/20) - (1 - z)^(-1/20 - i/2)`. -/
theorem primitive_f : EqOn (primitive f) g (ball 0 1) :=
  primitive_eq continuousOn_f (fun _ hz => hasDerivAt_g (ball_subset_halfPlane hz)) g_zero

/-- The primitive of `f` is not normal in the unit disc. -/
theorem not_normal_primitive_f : ¬ IsNormalOnDisc (primitive f) := by
  refine not_normal_of_growth (A := 1) (B := 0) (M := 0) one_pos (fun n hn => ?_) (fun n hn => ?_)
  · rw [primitive_f (pt_mem hn), g_pt, norm_zero]
  · rw [(primitive_deriv continuousOn_f (fun _ hz => hasDerivAt_g (ball_subset_halfPlane hz))
      g_zero (pt_mem hn)).deriv]
    linarith [growth hn]

/-- **Main theorem.** The function `f` is analytic, univalent and zero-free in the half-plane
`Re z < 1`, and its primitive `∫₀ᶻ f(t) dt` is not normal in the unit disc. -/
theorem counterexample :
    AnalyticOnNhd ℂ f {z : ℂ | z.re < 1} ∧ InjOn f {z : ℂ | z.re < 1} ∧
      (∀ z : ℂ, z.re < 1 → f z ≠ 0) ∧ ¬ IsNormalOnDisc (primitive f) :=
  ⟨analyticOnNhd_f, injOn_f, fun _ => f_ne_zero, not_normal_primitive_f⟩

/-- **Campbell's question for zero-free functions has a negative answer.** -/
theorem zeroFree_question_false :
    ¬ ∀ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 1) → InjOn h (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0) → IsNormalOnDisc (primitive h) := fun H =>
  not_normal_primitive_f (H f (analyticOnNhd_f.mono ball_subset_halfPlane)
    (injOn_f.mono ball_subset_halfPlane) fun _ hz => f_ne_zero (ball_subset_halfPlane hz))

/-- **Campbell's question has a negative answer**: the primitive of a univalent analytic function
in the unit disc need not be normal. -/
theorem campbell_question_false :
    ¬ ∀ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 1) → InjOn h (ball 0 1) →
      IsNormalOnDisc (primitive h) := fun H =>
  zeroFree_question_false fun h ha hi _ => H h ha hi

/-! ### The class `S` -/

/-- The normalised function `(f - f 0) / f' 0`. -/
noncomputable def fS (z : ℂ) : ℂ := (f z - f 0) / deriv f 0

/-- The function `(f - f 0) / f' 0` belongs to the class `S`. -/
theorem isClassS_fS : IsClassS fS := by
  have ha := analyticOnNhd_f.mono ball_subset_halfPlane
  refine ⟨fun z hz => ((ha z hz).sub analyticAt_const).div_const, fun z hz w hw h => ?_, ?_, ?_⟩
  · refine injOn_f (ball_subset_halfPlane hz) (ball_subset_halfPlane hw) ?_
    simpa [fS, div_left_inj' deriv_f_zero_ne] using h
  · simp [fS]
  · have h := ((differentiableAt_f (z := 0) (by simp)).hasDerivAt.sub_const (f 0)).div_const
      (deriv f 0)
    exact h.deriv.trans (div_self deriv_f_zero_ne)

/-- The primitive of `(f - f 0) / f' 0` is not normal in the unit disc. -/
theorem not_normal_primitive_fS : ¬ IsNormalOnDisc (primitive fS) := by
  have hD : 0 < ‖deriv f 0‖ := norm_pos_iff.2 deriv_f_zero_ne
  have hf0 : ‖f 0‖ = 1 / 2 := by simp [f_zero]
  have hG : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun z => (g z - f 0 * z) / deriv f 0) (fS z) z := by
    intro z hz
    have h := ((hasDerivAt_g (ball_subset_halfPlane hz)).sub
      ((hasDerivAt_id z).const_mul (f 0))).div_const (deriv f 0)
    exact h.congr_deriv (by rw [fS, mul_one])
  have h0 : (fun z => (g z - f 0 * z) / deriv f 0) 0 = 0 := by simp [g_zero]
  have hc : ContinuousOn fS (ball 0 1) := isClassS_fS.1.continuousOn
  refine not_normal_of_growth (A := 1 / ‖deriv f 0‖) (B := 1 / 2 / ‖deriv f 0‖)
    (M := 1 / 2 / ‖deriv f 0‖) (by positivity) (fun n hn => ?_) (fun n hn => ?_)
  · have hz : ‖(pt n : ℂ)‖ < 1 := by simpa using pt_mem hn
    rw [primitive_eq hc hG h0 (pt_mem hn)]
    simp only [g_pt, zero_sub, norm_div, norm_neg, norm_mul, hf0]
    gcongr
    linarith
  · have hz : ‖(pt n : ℂ)‖ < 1 := by simpa using pt_mem hn
    have hz0 := norm_nonneg (pt n : ℂ)
    rw [(primitive_deriv hc hG h0 (pt_mem hn)).deriv, fS, norm_div, one_div_mul_eq_div,
      ← sub_div, ← mul_div_assoc]
    gcongr
    have h1 := norm_sub_norm_le (f (pt n)) (f 0)
    rw [hf0] at h1
    have h2 : 0 ≤ 1 - ‖(pt n : ℂ)‖ ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith [growth hn, sq_nonneg ‖(pt n : ℂ)‖]

/-- **The class `S`.** The primitive of a function in the class `S` need not be normal. -/
theorem classS_question_false :
    ¬ ∀ h : ℂ → ℂ, IsClassS h → IsNormalOnDisc (primitive h) := fun H =>
  not_normal_primitive_fS (H fS isClassS_fS)

section Further

/-- For every analytic `h` in the unit disc, `primitive h` is a primitive of `h` there. -/
theorem hasDerivAt_primitive {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : HasDerivAt (primitive h) (h z) z := by
  obtain ⟨G, hG⟩ := hh.differentiableOn.isExactOn_ball
  exact primitive_deriv (G := fun w => G w - G 0) hh.continuousOn
    (fun w hw => (hG w hw).sub_const _) (sub_self _) hz

/-- The primitive takes the value `0` at the origin. -/
theorem primitive_zero (h : ℂ → ℂ) : primitive h 0 = 0 := by simp [primitive]

/-- The identity is normal in the unit disc, so `IsNormalOnDisc` is satisfiable. -/
theorem isNormalOnDisc_id : IsNormalOnDisc fun z => z := by
  refine ⟨1, fun z _ => ?_⟩
  rw [deriv_id'', norm_one, mul_one, div_le_one (by positivity)]
  nlinarith [sq_nonneg ‖z‖]

end Further

end CampbellPrimitiveUnivalent
