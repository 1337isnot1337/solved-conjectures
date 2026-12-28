import Conjectures.DurenTauberianCoefficients.Family
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The lacunary sum of oscillating waves

The perturbation `v` used for Theorem 2, its bounds in the right half-plane, its fast decay on the
real axis, and its size at the peak of each wave.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

/-! ### The scales -/

/-- `L_l = 4 · 2^l`. -/
def scaleLog (l : ℕ) : ℝ := 4 * 2 ^ l

/-- The scales `Y_l = exp (4 · 2^l)`, so that `Y_{l+1} = Y_l ^ 2`. -/
def scale (l : ℕ) : ℝ := Real.exp (scaleLog l)

/-- The frequencies `κ_l = (N+2) log Y_l`. -/
def freq (N l : ℕ) : ℝ := (N + 2) * scaleLog l

theorem scaleLog_ge (l : ℕ) : 4 ≤ scaleLog l := by
  have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  rw [scaleLog]; linarith

theorem scale_pos (l : ℕ) : 0 < scale l := Real.exp_pos _

theorem scale_ge (l : ℕ) : 2 ≤ scale l := by
  have := Real.add_one_le_exp (scaleLog l)
  have := scaleLog_ge l
  rw [scale]; linarith

theorem scale_succ (l : ℕ) : scale (l + 1) = scale l ^ 2 := by
  rw [scale, scale, ← Real.exp_nat_mul, scaleLog, scaleLog]; congr 1; push_cast; ring

theorem scale_mono : Monotone scale := monotone_nat_of_le_succ fun l => by
  rw [scale_succ]; nlinarith [scale_ge l]

theorem two_mul_scale_le (l : ℕ) : 2 * scale l ≤ scale (l + 1) := by
  rw [scale_succ]; nlinarith [scale_ge l]

theorem freq_ge (N l : ℕ) : 1 ≤ freq N l := by
  have h1 := scaleLog_ge l
  have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [freq]; nlinarith

/-- `min (y / Y_l) (Y_l / y)`. -/
def gap (y : ℝ) (l : ℕ) : ℝ := min (y / scale l) (scale l / y)

theorem gap_nonneg {y : ℝ} (hy : 0 < y) (l : ℕ) : 0 ≤ gap y l :=
  le_min (div_nonneg hy.le (scale_pos l).le) (div_nonneg (scale_pos l).le hy.le)

theorem gap_le_one {y : ℝ} (hy : 0 < y) (l : ℕ) : gap y l ≤ 1 := by
  rcases le_total y (scale l) with h | h
  · exact (min_le_left _ _).trans ((div_le_one (scale_pos l)).2 h)
  · exact (min_le_right _ _).trans ((div_le_one hy).2 h)

private def pot (y : ℝ) (l : ℕ) : ℝ := min (scale l) (2 * y) / y - y * min (2 / scale l) (2 / y)

private theorem gap_le_pot {y : ℝ} (hy : 0 < y) (l : ℕ) : gap y l ≤ pot y (l + 1) - pot y l := by
  have hs := scale_pos l
  have hs' := scale_pos (l + 1)
  have h2 := two_mul_scale_le l
  have m1 : min (scale l) (2 * y) ≤ min (scale (l + 1)) (2 * y) :=
    min_le_min_right _ (scale_mono l.le_succ)
  have m2 : min (2 / scale (l + 1)) (2 / y) ≤ min (2 / scale l) (2 / y) :=
    min_le_min_right _ (div_le_div_of_nonneg_left (by norm_num) hs (scale_mono l.le_succ))
  rw [pot, pot]
  rcases le_or_gt (scale l) y with h | h
  · have a1 : 2 * scale l ≤ min (scale (l + 1)) (2 * y) := le_min h2 (by linarith)
    have a2 : min (scale l) (2 * y) ≤ scale l := min_le_left _ _
    have a3 : gap y l ≤ scale l / y := min_le_right _ _
    have a4 : scale l / y ≤ min (scale (l + 1)) (2 * y) / y - min (scale l) (2 * y) / y := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hy.le
    have a5 := mul_le_mul_of_nonneg_left m2 hy.le
    linarith
  · have a1 : min (2 / scale (l + 1)) (2 / y) ≤ 1 / scale l := by
      refine (min_le_left _ _).trans ?_
      rw [div_le_div_iff₀ hs' hs]; linarith
    have a2 : 2 / scale l ≤ min (2 / scale l) (2 / y) :=
      le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) hy h.le)
    have a3 : gap y l ≤ y / scale l := min_le_left _ _
    have a4 := div_le_div_of_nonneg_right m1 hy.le
    have a5 : 2 / scale l - 1 / scale l = 1 / scale l := by ring
    have a6 := mul_le_mul_of_nonneg_left (by linarith : 1 / scale l ≤
      min (2 / scale l) (2 / y) - min (2 / scale (l + 1)) (2 / y)) hy.le
    rw [mul_one_div, mul_sub] at a6
    linarith

theorem sum_gap_le {y : ℝ} (hy : 0 < y) (n : ℕ) : ∑ l ∈ Finset.range n, gap y l ≤ 4 := by
  refine (Finset.sum_le_sum fun l _ => gap_le_pot hy l).trans ?_
  rw [Finset.sum_range_sub]
  have h1 : pot y n ≤ 2 := by
    have : min (scale n) (2 * y) / y ≤ 2 := by
      rw [div_le_iff₀ hy]; exact min_le_right _ _
    have h3 : 0 ≤ y * min (2 / scale n) (2 / y) :=
      mul_nonneg hy.le (le_min (div_nonneg (by norm_num) (scale_pos n).le) (by positivity))
    rw [pot]; linarith
  have h2 : -2 ≤ pot y 0 := by
    have h3 : 0 ≤ min (scale 0) (2 * y) / y :=
      div_nonneg (le_min (scale_pos 0).le (by positivity)) hy.le
    have h4 : y * min (2 / scale 0) (2 / y) ≤ y * (2 / y) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hy.le
    rw [mul_div_cancel₀ _ hy.ne'] at h4
    rw [pot]; linarith
  linarith

theorem summable_gap {y : ℝ} (hy : 0 < y) : Summable (gap y) :=
  summable_of_sum_range_le (gap_nonneg hy) (sum_gap_le hy)

theorem tsum_gap_le {y : ℝ} (hy : 0 < y) : ∑' l, gap y l ≤ 4 :=
  Real.tsum_le_of_sum_range_le (gap_nonneg hy) (sum_gap_le hy)

theorem gap_one (l : ℕ) : gap 1 l = 1 / scale l := by
  have := scale_ge l
  rw [gap, div_one]
  refine min_eq_left ?_
  rw [div_le_iff₀ (scale_pos l)]; nlinarith

theorem norm_le_of_gap {F : ℕ → ℂ} {y B : ℝ} (hy : 0 < y) (hF : ∀ l, ‖F l‖ ≤ B * gap y l)
    (hB : 0 ≤ B) : Summable F ∧ ‖∑' l, F l‖ ≤ B * 4 := by
  have hs := (summable_gap hy).mul_left B
  refine ⟨hs.of_norm_bounded hF, (tsum_of_norm_bounded hs.hasSum hF).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_gap_le hy) hB

theorem scale_rpow_mul_gap_le {y τ : ℝ} (hy : 0 < y) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (l : ℕ) :
    scale l ^ τ * gap y l ≤ y ^ τ := by
  have hs := scale_pos l
  rcases le_total (scale l) y with h | h
  · calc _ ≤ y ^ τ * 1 := mul_le_mul (Real.rpow_le_rpow hs.le h h0) (gap_le_one hy l)
          (gap_nonneg hy l) (Real.rpow_nonneg hy.le _)
      _ = _ := mul_one _
  · have h2 : (scale l / y) ^ τ ≤ scale l / y := by
      conv_rhs => rw [← Real.rpow_one (scale l / y)]
      exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hy).2 h) h1
    have h3 : scale l ^ τ = (scale l / y) ^ τ * y ^ τ := by
      rw [← Real.mul_rpow (by positivity) hy.le, div_mul_cancel₀ _ hy.ne']
    rw [h3]
    calc _ ≤ scale l / y * y ^ τ * (y / scale l) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hy.le _))
            (min_le_left _ _) (gap_nonneg hy l) (by positivity)
      _ = _ := by field_simp

/-! ### One wave -/

/-- The wave `(4t/(1+t)²)^N cos(κ log t)/cosh(πκ/2)`. -/
def bump (N : ℕ) (κ : ℝ) (t : ℂ) : ℂ :=
  (4 * t / (1 + t) ^ 2) ^ N * Complex.cos (κ * Complex.log t) / Real.cosh (Real.pi * κ / 2)

private theorem norm_exp_le_cosh (w : ℂ) : ‖Complex.exp (w * Complex.I)‖ +
    ‖Complex.exp (-w * Complex.I)‖ = 2 * Real.cosh w.im := by
  rw [Complex.norm_exp, Complex.norm_exp, Real.cosh_eq]
  simp
  ring

theorem norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.cosh w.im := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos, mul_comm _ (2 : ℝ)]
  exact (norm_add_le _ _).trans (norm_exp_le_cosh w).le

theorem norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.cosh w.im := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    div_le_iff₀ two_pos, mul_comm _ (2 : ℝ)]
  refine (norm_sub_le _ _).trans ?_
  rw [add_comm]
  exact (norm_exp_le_cosh w).le

private theorem cosh_arg_le {κ : ℝ} (hκ : 0 ≤ κ) {t : ℂ} (ht : 0 < t.re) :
    Real.cosh ((κ : ℂ) * Complex.log t).im ≤ Real.cosh (Real.pi * κ / 2) := by
  have h1 : |t.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
  rw [Real.cosh_le_cosh, Complex.im_ofReal_mul, Complex.log_im, abs_mul, abs_of_nonneg hκ,
    abs_of_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le hκ) two_pos.le)]
  nlinarith

private theorem one_add_sq_le {t : ℂ} (ht : 0 < t.re) : 1 + ‖t‖ ^ 2 ≤ ‖1 + t‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

private theorem one_add_ne {t : ℂ} (ht : 0 < t.re) : 1 + t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private theorem kernel_le {t : ℂ} (ht : 0 < t.re) :
    ‖4 * t / (1 + t) ^ 2‖ ≤ 4 * min ‖t‖ (1 / ‖t‖) := by
  have h0 : 0 < ‖t‖ := lt_of_lt_of_le ht (Complex.re_le_norm t)
  have h1 := one_add_sq_le ht
  have hpos : 0 < ‖1 + t‖ ^ 2 := by nlinarith [sq_nonneg ‖t‖]
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by norm_num)
  · rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg ‖t‖]
  · rw [div_le_div_iff₀ hpos h0]; nlinarith

theorem norm_bump_le {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {t : ℂ} (ht : 0 < t.re) :
    ‖bump N κ t‖ ≤ 4 ^ N * min ‖t‖ (1 / ‖t‖) ^ N := by
  have hc : 0 < Real.cosh (Real.pi * κ / 2) := Real.cosh_pos _
  rw [bump, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le,
    div_le_iff₀ hc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (kernel_le ht) N)
    ((norm_cos_le _).trans (cosh_arg_le hκ ht)) (norm_nonneg _) (by positivity)

/-- The derivative of a wave. -/
def bumpD (N : ℕ) (κ : ℝ) (t : ℂ) : ℂ :=
  (4 * t / (1 + t) ^ 2) ^ N * (N * ((1 - t) / (1 + t)) * Complex.cos (κ * Complex.log t) -
    κ * Complex.sin (κ * Complex.log t)) / (t * Real.cosh (Real.pi * κ / 2))

private theorem bump_algebra {a b C S κ t c P n : ℂ} (ht : t ≠ 0) (hc : c ≠ 0) :
    (n * P * (a * b / t) * C + P * a * (-S * (κ * t⁻¹))) / c =
      P * a * (n * b * C - κ * S) / (t * c) := by
  field_simp
  ring

theorem hasDerivAt_bump (N : ℕ) (κ : ℝ) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (bump N κ) (bumpD N κ t) t := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have h1 := one_add_ne ht
  have hc : (Real.cosh (Real.pi * κ / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have d1 : HasDerivAt (fun t : ℂ => (1 + t) ^ 2) (2 * (1 + t)) t :=
    HasDerivAt.congr_deriv (((hasDerivAt_id' t).const_add 1).fun_pow 2) (by push_cast; ring)
  have d2 : HasDerivAt (fun t : ℂ => 4 * t / (1 + t) ^ 2)
      (4 * t / (1 + t) ^ 2 * ((1 - t) / (1 + t)) / t) t := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_id' t).const_mul 4).fun_div d1 (pow_ne_zero 2 h1)) ?_
    field_simp
    ring
  have d3 := ((Complex.hasDerivAt_log (Or.inl ht)).const_mul (κ : ℂ)).ccos
  have d4 := ((d2.fun_pow N).fun_mul d3).div_const (Real.cosh (Real.pi * κ / 2) : ℂ)
  refine HasDerivAt.congr_deriv (f := bump N κ) d4 ?_
  rw [bumpD]
  rcases N with _ | N
  · simp; field_simp
  · rw [Nat.add_sub_cancel, pow_succ]
    exact bump_algebra ht0 hc

theorem norm_bumpD_le {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {t : ℂ} (ht : 0 < t.re) :
    ‖bumpD N κ t‖ ≤ 4 ^ N * min ‖t‖ (1 / ‖t‖) ^ N * (N + κ) / ‖t‖ := by
  have h0 : 0 < ‖t‖ := lt_of_lt_of_le ht (Complex.re_le_norm t)
  have hc : 0 < Real.cosh (Real.pi * κ / 2) := Real.cosh_pos _
  have h1 : ‖(1 - t) / (1 + t)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 (one_add_ne ht))]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  have h2 := cosh_arg_le hκ ht
  have h3 : ‖(N : ℂ) * ((1 - t) / (1 + t)) * Complex.cos (κ * Complex.log t) -
      κ * Complex.sin (κ * Complex.log t)‖ ≤ (N + κ) * Real.cosh (Real.pi * κ / 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hκ, add_mul]
    refine add_le_add (mul_le_mul ?_ ((norm_cos_le _).trans h2) (norm_nonneg _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left ((norm_sin_le _).trans h2) hκ)
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1
  rw [bumpD, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le,
    div_le_div_iff₀ (by positivity) h0, ← mul_pow]
  calc _ ≤ (4 * min ‖t‖ (1 / ‖t‖)) ^ N * ((N + κ) * Real.cosh (Real.pi * κ / 2)) * ‖t‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) (kernel_le ht) N) h3 (norm_nonneg _) ?_) h0.le
        exact pow_nonneg ((norm_nonneg _).trans (kernel_le ht)) N
    _ = _ := by ring

theorem bump_conj (N : ℕ) (κ : ℝ) {t : ℂ} (ht : 0 < t.re) :
    bump N κ (conj t) = conj (bump N κ t) := by
  have harg : t.arg ≠ Real.pi := by
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
    intro h
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  simp only [bump, map_div₀, map_mul, map_pow, map_add, map_one, Complex.conj_ofReal,
    Complex.log_conj _ harg, map_ofNat]
  rw [← Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-! ### The sum -/

/-- One term of the sum. -/
def term (N : ℕ) (σ : ℝ) (l : ℕ) (H : ℂ) : ℂ :=
  ((scale l ^ (1 - σ) / freq N l : ℝ) : ℂ) * bump N (freq N l) (H / scale l)

/-- The function `v` of Section 5, with a free factor `ε`. -/
def wave (N : ℕ) (σ ε : ℝ) (H : ℂ) : ℂ := ε * ∑' l, term N σ l H

variable {N : ℕ} {σ ε : ℝ}

private theorem div_scale_re {H : ℂ} (hH : 0 < H.re) (l : ℕ) : 0 < (H / scale l).re := by
  rw [Complex.div_ofReal_re]; exact div_pos hH (scale_pos l)

private theorem min_div_scale (H : ℂ) (l : ℕ) :
    min ‖H / scale l‖ (1 / ‖H / scale l‖) = gap ‖H‖ l := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (scale_pos l).le, one_div_div, gap]

private theorem norm_coeff (l : ℕ) :
    ‖((scale l ^ (1 - σ) / freq N l : ℝ) : ℂ)‖ = scale l ^ (1 - σ) / freq N l := by
  rw [Complex.norm_real, Real.norm_of_nonneg]
  exact div_nonneg (Real.rpow_nonneg (scale_pos l).le _) (zero_le_one.trans (freq_ge N l))

private theorem norm_pos_of_re {H : ℂ} (hH : 0 < H.re) : 0 < ‖H‖ :=
  hH.trans_le (Complex.re_le_norm H)

/-- The basic bound for one term, with a spare power of the gap. -/
theorem norm_term_le_pow (h0 : 0 < σ) (h1 : σ < 1) (hN : 1 ≤ N) {H : ℂ} (hH : 0 < H.re) (l : ℕ) :
    ‖term N σ l H‖ ≤ 4 ^ N * ‖H‖ ^ (1 - σ) * gap ‖H‖ l ^ (N - 1) := by
  have hy := norm_pos_of_re hH
  have hf := freq_ge N l
  have hg := gap_nonneg hy l
  have hs : 0 ≤ scale l ^ (1 - σ) := Real.rpow_nonneg (scale_pos l).le _
  have hb := norm_bump_le (N := N) (zero_le_one.trans hf) (div_scale_re hH l)
  rw [min_div_scale] at hb
  have hm := scale_rpow_mul_gap_le hy (by linarith : 0 ≤ 1 - σ) (by linarith) l
  rw [term, norm_mul, norm_coeff]
  calc _ ≤ scale l ^ (1 - σ) * (4 ^ N * gap ‖H‖ l ^ N) :=
        mul_le_mul (div_le_self hs hf) hb (norm_nonneg _) hs
    _ = 4 ^ N * (scale l ^ (1 - σ) * gap ‖H‖ l) * gap ‖H‖ l ^ (N - 1) := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ (gap ‖H‖ l)]; ring
    _ ≤ _ := by gcongr

theorem norm_term_le (h0 : 0 < σ) (h1 : σ < 1) (hN : 2 ≤ N) {H : ℂ} (hH : 0 < H.re) (l : ℕ) :
    ‖term N σ l H‖ ≤ 4 ^ N * ‖H‖ ^ (1 - σ) * gap ‖H‖ l := by
  have hy := norm_pos_of_re hH
  refine (norm_term_le_pow h0 h1 (by omega) hH l).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_of_le_one (gap_nonneg hy l) (gap_le_one hy l) (by omega)

theorem hasDerivAt_term {H : ℂ} (hH : 0 < H.re) (l : ℕ) :
    HasDerivAt (term N σ l) (((scale l ^ (1 - σ) / freq N l : ℝ) : ℂ) *
      (bumpD N (freq N l) (H / scale l) * (1 / scale l))) H :=
  ((hasDerivAt_bump N (freq N l) (div_scale_re hH l)).comp H
    ((hasDerivAt_id' H).div_const _)).const_mul _

theorem norm_deriv_term_le (h0 : 0 < σ) (h1 : σ < 1) (hN : 2 ≤ N) {H : ℂ} (hH : 0 < H.re) (l : ℕ) :
    ‖deriv (term N σ l) H‖ ≤ 4 ^ N * (N + 1) * ‖H‖ ^ (-σ) * gap ‖H‖ l := by
  have hy := norm_pos_of_re hH
  have hf := freq_ge N l
  have hf0 : 0 < freq N l := by linarith
  have hsp := scale_pos l
  have hg := gap_nonneg hy l
  have hs : 0 ≤ scale l ^ (1 - σ) := Real.rpow_nonneg hsp.le _
  have hb := norm_bumpD_le (N := N) hf0.le (div_scale_re hH l)
  rw [min_div_scale] at hb
  have hm := scale_rpow_mul_gap_le hy (by linarith : 0 ≤ 1 - σ) (by linarith) l
  have e1 : ‖(1 : ℂ) / scale l‖ = 1 / scale l := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hsp.le]
  have e2 : ‖H / scale l‖ = ‖H‖ / scale l := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsp.le]
  have e3 : ‖H‖ ^ (-σ) = ‖H‖ ^ (1 - σ) / ‖H‖ := by
    rw [sub_eq_neg_add, Real.rpow_add_one hy.ne', mul_div_cancel_right₀ _ hy.ne']
  have e4 : (N + freq N l) / freq N l ≤ N + 1 := by
    rw [div_le_iff₀ hf0]; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have e5 : gap ‖H‖ l ^ N ≤ gap ‖H‖ l * gap ‖H‖ l := by
    rw [← sq]; exact pow_le_pow_of_le_one hg (gap_le_one hy l) hN
  rw [(hasDerivAt_term hH l).deriv, norm_mul, norm_mul, norm_coeff, e1]
  rw [e2] at hb
  calc _ ≤ scale l ^ (1 - σ) / freq N l * (4 ^ N * gap ‖H‖ l ^ N * (N + freq N l) /
        (‖H‖ / scale l) * (1 / scale l)) := by gcongr
    _ = 4 ^ N * scale l ^ (1 - σ) * gap ‖H‖ l ^ N * ((N + freq N l) / freq N l) / ‖H‖ := by
        field_simp
    _ ≤ 4 ^ N * scale l ^ (1 - σ) * (gap ‖H‖ l * gap ‖H‖ l) * (N + 1) / ‖H‖ := by gcongr
    _ = 4 ^ N * (N + 1) * (scale l ^ (1 - σ) * gap ‖H‖ l) / ‖H‖ * gap ‖H‖ l := by ring
    _ ≤ 4 ^ N * (N + 1) * (‖H‖ ^ (1 - σ)) / ‖H‖ * gap ‖H‖ l := by gcongr
    _ = _ := by rw [e3]; ring

private theorem wave_local (h0 : 0 < σ) (h1 : σ < 1) (hN : 2 ≤ N) {H : ℂ} (hH : 0 < H.re) :
    DifferentiableAt ℂ (fun w => ∑' l, term N σ l w) H ∧
      HasSum (fun l => deriv (term N σ l) H) (deriv (fun w => ∑' l, term N σ l w) H) := by
  set R := ‖H‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  set U : Set ℂ := {w | 0 < w.re} ∩ ball 0 R with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hHU : H ∈ U := ⟨hH, by rw [mem_ball_zero_iff]; linarith⟩
  have hu : Summable fun l => 4 ^ N * R ^ (1 - σ) * R * gap 1 l :=
    (summable_gap one_pos).mul_left _
  have hd : ∀ l, DifferentiableOn ℂ (term N σ l) U := fun l w hw =>
    (hasDerivAt_term hw.1 l).differentiableAt.differentiableWithinAt
  have hle : ∀ (l : ℕ) (w : ℂ), w ∈ U →
      ‖term N σ l w‖ ≤ 4 ^ N * R ^ (1 - σ) * R * gap 1 l := fun l w hw => by
    have hw2 : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw.2).le
    have hs := scale_pos l
    refine (norm_term_le h0 h1 hN hw.1 l).trans ?_
    rw [gap_one, mul_assoc (4 ^ N * R ^ (1 - σ))]
    refine mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hw2 (by linarith)) (by positivity)) ?_
      (gap_nonneg (norm_pos_of_re hw.1) l) (by positivity)
    refine (min_le_left _ _).trans ?_
    rw [mul_one_div]
    gcongr
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm hu hd hUo hle).differentiableAt
    (hUo.mem_nhds hHU), Complex.hasSum_deriv_of_summable_norm hu hd hUo hle hHU⟩

/-- The sum satisfies the hypotheses of the family. -/
theorem wave_isWave (h0 : 0 < σ) (h1 : σ < 1) (hN : 2 ≤ N) (hε : 0 ≤ ε) :
    Wave σ (ε * (4 ^ (N + 1) * (N + 1))) (wave N σ ε) := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨fun H hH => ?_, fun H hH => ?_, fun H hH => ?_, fun H hH => ?_⟩
  · exact ((wave_local h0 h1 hN hH).1.const_mul _).differentiableWithinAt
  · rw [wave, wave, map_mul, Complex.conj_ofReal, Complex.conj_tsum]
    congr 2 with l
    rw [term, term, map_mul, Complex.conj_ofReal, ← bump_conj _ _ (div_scale_re hH l), map_div₀,
      Complex.conj_ofReal]
  · have h2 := (norm_le_of_gap (norm_pos_of_re hH) (norm_term_le h0 h1 hN hH) (by positivity)).2
    rw [wave, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    have h3 : 0 ≤ ‖H‖ ^ (1 - σ) := Real.rpow_nonneg (norm_nonneg _) _
    calc _ ≤ ε * (4 ^ N * ‖H‖ ^ (1 - σ) * 4) := mul_le_mul_of_nonneg_left h2 hε
      _ = ε * (4 ^ (N + 1) * 1) * ‖H‖ ^ (1 - σ) := by ring
      _ ≤ _ := by gcongr; linarith
  · have hl := wave_local h0 h1 hN hH
    have h2 := (norm_le_of_gap (norm_pos_of_re hH) (norm_deriv_term_le h0 h1 hN hH)
      (by positivity)).2
    rw [hl.2.tsum_eq] at h2
    have h4 : deriv (wave N σ ε) H = ε * deriv (fun w => ∑' l, term N σ l w) H :=
      (hl.1.hasDerivAt.const_mul (ε : ℂ)).deriv
    rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    calc _ ≤ ε * (4 ^ N * (N + 1) * ‖H‖ ^ (-σ) * 4) := mul_le_mul_of_nonneg_left h2 hε
      _ = _ := by ring

/-- Fast decay on the real axis. -/
theorem norm_wave_real_le (h0 : 0 < σ) (hε : 0 ≤ ε) {x : ℝ} (hx : 1 ≤ x) :
    ‖wave N σ ε x‖ ≤ ε * (8 * 4 ^ N) * (x ^ N)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hterm : ∀ l, ‖term N σ l x‖ ≤ 2 * 4 ^ N * (x ^ N)⁻¹ * gap 1 l := fun l => by
    have hs := scale_pos l
    have hs1 : 1 ≤ scale l := by linarith [scale_ge l]
    have hf := freq_ge N l
    have hf0 : 0 < freq N l := by linarith
    have hr : ((x : ℂ) / scale l) = ((x / scale l : ℝ) : ℂ) := by push_cast; rfl
    have ht0 : 0 < x / scale l := by positivity
    have hc : 0 < Real.cosh (Real.pi * freq N l / 2) := Real.cosh_pos _
    have b1 : ‖Complex.cos (freq N l * Complex.log ((x / scale l : ℝ) : ℂ))‖ ≤ 1 := by
      rw [← Complex.ofReal_log ht0.le, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
        Complex.norm_real]
      exact Real.abs_cos_le_one _
    have b2 : ‖4 * ((x / scale l : ℝ) : ℂ) / (1 + ((x / scale l : ℝ) : ℂ)) ^ 2‖ ≤
        4 * (scale l / x) := by
      refine (kernel_le (by rwa [Complex.ofReal_re])).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le, one_div_div]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have b3 : scale l ^ (N + 2) / 2 ≤ Real.cosh (Real.pi * freq N l / 2) := by
      have : Real.exp (freq N l) = scale l ^ (N + 2) := by
        rw [scale, ← Real.exp_nat_mul, freq]; push_cast; rfl
      rw [← this, Real.cosh_eq]
      have h2 : Real.exp (freq N l) ≤ Real.exp (Real.pi * freq N l / 2) :=
        Real.exp_le_exp.2 (by nlinarith [Real.two_le_pi])
      linarith [Real.exp_pos (-(Real.pi * freq N l / 2))]
    rw [term, norm_mul, norm_coeff, hr, bump, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc.le, gap_one]
    have b4 : scale l ^ (1 - σ) ≤ scale l := by
      conv_rhs => rw [← Real.rpow_one (scale l)]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    calc _ ≤ scale l / 1 * ((4 * (scale l / x)) ^ N * 1 / (scale l ^ (N + 2) / 2)) := by
          gcongr
      _ = _ := by rw [mul_pow, div_pow]; field_simp; ring
  have h2 := (norm_le_of_gap one_pos hterm (by positivity)).2
  rw [wave, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  calc _ ≤ ε * (2 * 4 ^ N * (x ^ N)⁻¹ * 4) := mul_le_mul_of_nonneg_left h2 hε
    _ = _ := by ring

/-! ### The peaks -/

/-- The point `Y_l e^{i(π/2 - 1/κ_l)}`. -/
def peak (N l : ℕ) : ℂ :=
  scale l * Complex.exp (((Real.pi / 2 - 1 / freq N l : ℝ) : ℂ) * Complex.I)

private theorem inv_freq (N l : ℕ) : 0 < 1 / freq N l ∧ 1 / freq N l ≤ 1 := by
  have h := freq_ge N l
  exact ⟨by positivity, (div_le_one (by linarith)).2 h⟩

theorem norm_peak (N l : ℕ) : ‖peak N l‖ = scale l := by
  rw [peak, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (scale_pos l).le]

theorem peak_re (N l : ℕ) : (peak N l).re = scale l * Real.sin (1 / freq N l) := by
  rw [peak, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]

theorem peak_re_ge (N l : ℕ) : scale l / (2 * freq N l) ≤ (peak N l).re := by
  have h := inv_freq N l
  have hf := freq_ge N l
  have hpi := Real.pi_le_four
  have h2 := Real.mul_le_sin h.1.le (by linarith [Real.two_le_pi])
  rw [peak_re, show scale l / (2 * freq N l) = scale l * (1 / 2 * (1 / freq N l)) by field_simp]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) (scale_pos l).le
  refine mul_le_mul_of_nonneg_right ?_ h.1.le
  rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith

theorem peak_re_pos (N l : ℕ) : 0 < (peak N l).re :=
  lt_of_lt_of_le (div_pos (scale_pos l) (by linarith [freq_ge N l])) (peak_re_ge N l)

private theorem peak_term_ge (l : ℕ) :
    scale l ^ (1 - σ) / freq N l * (Real.exp (-1) / 2) ≤ ‖term N σ l (peak N l)‖ := by
  have hs := scale_pos l
  have hsC : (scale l : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hf := freq_ge N l
  have hf0 : 0 < freq N l := by linarith
  have hi := inv_freq N l
  have hpi := Real.two_le_pi
  set θ := Real.pi / 2 - 1 / freq N l with hθ
  have ht : peak N l / scale l = Complex.exp (θ * Complex.I) := by
    rw [peak, mul_div_cancel_left₀ _ hsC]
  have hc : 0 < Real.cosh (Real.pi * freq N l / 2) := Real.cosh_pos _
  have hlog : Complex.log (Complex.exp (θ * Complex.I)) = θ * Complex.I := by
    refine Complex.log_exp ?_ ?_ <;> simp <;> linarith [Real.pi_pos]
  have hnt : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hcosh : ‖Complex.cos (freq N l * (θ * Complex.I))‖ = Real.cosh (freq N l * θ) := by
    rw [← mul_assoc, Complex.cos_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_cosh,
      Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hker : 1 ≤ ‖4 * Complex.exp (θ * Complex.I) / (1 + Complex.exp (θ * Complex.I)) ^ 2‖ := by
    have hre : 0 < (Complex.exp (θ * Complex.I)).re := by
      rw [← ht]; exact div_scale_re (peak_re_pos N l) l
    have h1 : ‖1 + Complex.exp (θ * Complex.I)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, hnt]; norm_num
    have h2 : 0 < ‖1 + Complex.exp (θ * Complex.I)‖ := norm_pos_iff.2 (one_add_ne hre)
    rw [norm_div, norm_mul, hnt, mul_one, norm_pow, Complex.norm_ofNat, one_le_div (by positivity)]
    nlinarith
  rw [term, norm_mul, norm_coeff, ht, bump, hlog, norm_div, norm_mul, norm_pow, hcosh,
    Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ hc]
  have k1 : Real.cosh (Real.pi * freq N l / 2) ≤ Real.exp (Real.pi * freq N l / 2) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(Real.pi * freq N l / 2)) ≤ Real.exp (Real.pi * freq N l / 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have k2 : Real.exp (-1) * Real.exp (Real.pi * freq N l / 2) = Real.exp (freq N l * θ) := by
    rw [← Real.exp_add]; congr 1; rw [hθ]; field_simp; ring
  have k3 : Real.exp (freq N l * θ) / 2 ≤ Real.cosh (freq N l * θ) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(freq N l * θ))]
  calc Real.exp (-1) / 2 * Real.cosh (Real.pi * freq N l / 2)
      ≤ Real.exp (-1) / 2 * Real.exp (Real.pi * freq N l / 2) := by gcongr
    _ = Real.exp (freq N l * θ) / 2 := by rw [← k2]; ring
    _ ≤ 1 * Real.cosh (freq N l * θ) := by rw [one_mul]; exact k3
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hker) (Real.cosh_pos _).le

private theorem gap_sq_le {i l : ℕ} (h : i ≠ l) : gap (scale l) i ^ 2 ≤ 1 / scale l := by
  have hl := scale_pos l
  have hi := scale_pos i
  have hg := gap_nonneg hl i
  rcases lt_or_gt_of_ne h with h | h
  · have h1 : scale i ^ 2 ≤ scale l := by rw [← scale_succ]; exact scale_mono h
    calc _ ≤ (scale i / scale l) ^ 2 := pow_le_pow_left₀ hg (min_le_right _ _) 2
      _ = scale i ^ 2 / scale l ^ 2 := div_pow _ _ _
      _ ≤ scale l / scale l ^ 2 := by gcongr
      _ = _ := by field_simp
  · have h1 : scale l ^ 2 ≤ scale i := by rw [← scale_succ]; exact scale_mono h
    calc _ ≤ gap (scale l) i := pow_le_of_le_one hg (gap_le_one hl i) two_ne_zero
      _ ≤ scale l / scale i := min_le_left _ _
      _ ≤ scale l / scale l ^ 2 := by gcongr
      _ = _ := by field_simp

/-- The size of the sum at a peak. -/
theorem norm_wave_peak_ge (h0 : 0 < σ) (h1 : σ < 1) (hN : 4 ≤ N) (hε : 0 ≤ ε) (l : ℕ) :
    ε * scale l ^ (1 - σ) * (Real.exp (-1) / 2 / freq N l - 4 ^ (N + 1) / scale l) ≤
      ‖wave N σ ε (peak N l)‖ := by
  classical
  have hs := scale_pos l
  have hp : 0 ≤ scale l ^ (1 - σ) := Real.rpow_nonneg hs.le _
  have hre := peak_re_pos N l
  have hsum := (norm_le_of_gap (norm_pos_of_re hre)
    (norm_term_le (N := N) h0 h1 (by omega) hre)
    (by positivity)).1
  have hrest : ∀ i, ‖if i = l then 0 else term N σ i (peak N l)‖ ≤
      4 ^ N * scale l ^ (1 - σ) / scale l * gap (scale l) i := fun i => by
    have hg := gap_nonneg hs i
    split_ifs with h
    · rw [norm_zero]; positivity
    · have h2 := norm_term_le_pow h0 h1 (by omega : 1 ≤ N) hre i
      rw [norm_peak] at h2
      have h3 : gap (scale l) i ^ (N - 1) ≤ 1 / scale l * gap (scale l) i := by
        calc _ ≤ gap (scale l) i ^ 3 := pow_le_pow_of_le_one hg (gap_le_one hs i) (by omega)
          _ = gap (scale l) i ^ 2 * gap (scale l) i := pow_succ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right (gap_sq_le h) hg
      calc _ ≤ 4 ^ N * scale l ^ (1 - σ) * (1 / scale l * gap (scale l) i) :=
            h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = _ := by ring
  have h4 := (norm_le_of_gap hs hrest (by positivity)).2
  have h5 := hsum.tsum_eq_add_tsum_ite l
  have h6 := peak_term_ge (N := N) (σ := σ) l
  rw [wave, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [h5]
  have h7 := norm_sub_le_norm_add (term N σ l (peak N l))
    (∑' i, if i = l then 0 else term N σ i (peak N l))
  have h8 : scale l ^ (1 - σ) * (Real.exp (-1) / 2 / freq N l - 4 ^ (N + 1) / scale l) =
      scale l ^ (1 - σ) / freq N l * (Real.exp (-1) / 2) -
        4 ^ N * scale l ^ (1 - σ) / scale l * 4 := by ring
  rw [h8]
  linarith

end
end DurenTauberianCoefficients
