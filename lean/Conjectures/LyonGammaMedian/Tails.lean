import Conjectures.LyonGammaMedian.BergPedersen
import Conjectures.LyonGammaMedian.Series
import Conjectures.LyonGammaMedian.Interval
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# The two analytic ranges `a ≤ 1/10` and `a ≥ 7`
-/

namespace LyonGammaMedian

open Real Set Filter Topology MeasureTheory intervalIntegral
open Finset (range sum_range_succ sum_range_succ' sum_sub_distrib sum_congr sum_le_sum mul_sum sum_div)

/-- Lyon's function `A(a) = 2^{1/a} m(a) - a`. -/
noncomputable def A (a : ℝ) : ℝ := (2:ℝ) ^ (1 / a) * med a - a

/-- `v(a) = e^{log 2 / a} m(a)`. -/
noncomputable def v (a : ℝ) : ℝ := exp (log 2 / a) * med a

/-- `v'`. -/
noncomputable def v' (a : ℝ) : ℝ := exp (log 2 / a) * (med' a - log 2 * med a / a ^ 2)

lemma A_eq (a : ℝ) : A a = v a - a := by
  unfold A v; rw [rpow_def_of_pos two_pos, mul_one_div]

lemma hasDerivAt_v {a : ℝ} (ha : 0 < a) : HasDerivAt v (v' a) a := by
  have h : HasDerivAt (fun a => log 2 / a) (-(log 2 / a ^ 2)) a := by
    have := (hasDerivAt_inv ha.ne').const_mul (log 2)
    refine this.congr_deriv ?_
    ring
  refine (h.exp.mul (hasDerivAt_med ha)).congr_deriv ?_
  unfold v'; ring

lemma hasDerivAt_A {a : ℝ} (ha : 0 < a) : HasDerivAt A (v' a - 1) a := by
  have e : A = fun a => v a - a := funext A_eq
  rw [e]; exact (hasDerivAt_v ha).sub (hasDerivAt_id a)

/-- The criterion: `A'(a) < 0` iff `m'(a) < e^{-log 2/a} + log 2 · m(a)/a²`. -/
lemma v'_lt_one_iff (a : ℝ) :
    v' a < 1 ↔ med' a < exp (-(log 2) / a) + log 2 * med a / a ^ 2 := by
  unfold v'
  rw [neg_div, exp_neg, ← sub_lt_iff_lt_add, ← one_div, lt_div_iff₀ (exp_pos _), mul_comm]

/-! ### Elementary constants (equation (1)) -/

lemma log_two_bounds : 693 / 1000 < log 2 ∧ log 2 < 7 / 10 :=
  ⟨by have := log_two_gt_d9; linarith, by have := log_two_lt_d9; linarith⟩

lemma pi_sq_lt_ten : π ^ 2 < 10 := by
  have h1 := pi_lt_d2
  have h2 := pi_pos
  nlinarith

lemma log_lt_of_logHi {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {p q : ℕ} (hq : 0 < q)
    (h : logHi n d * q < p * (Sc:ℤ)) : log (n / d) < p / q := by
  have s := (log_spec hn hd).2
  have c : (logHi n d : ℝ) * q < p * Sc := by exact_mod_cast h
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  have := (mul_le_mul_of_nonneg_right s qR.le).trans_lt c
  rw [lt_div_iff₀ qR]
  exact lt_of_mul_lt_mul_right (by linarith) ScR_pos.le

lemma log_three_halves : log (3 / 2) < 41 / 100 := by
  have := log_lt_of_logHi (n := 3) (d := 2) (p := 41) (q := 100) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  exact_mod_cast this

lemma harmonic_sub_log_lt_gamma :
    (harmonic 100 : ℝ) - log 101 < eulerMascheroniConstant := by
  have := eulerMascheroniSeq_lt_eulerMascheroniConstant 100
  unfold eulerMascheroniSeq at this
  norm_num at this ⊢
  exact this

lemma gamma_gt : 57 / 100 < eulerMascheroniConstant := by
  refine lt_trans ?_ harmonic_sub_log_lt_gamma
  have h : (harmonic 100 : ℚ) > 5187 / 1000 := by decide +kernel
  have hR : (5187:ℝ) / 1000 < (harmonic 100 : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 h
    simpa using this
  have l := log_lt_of_logHi (n := 101) (d := 1) (p := 4616) (q := 1000) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at l
  linarith

/-! ### The large range `a ≥ 7` -/

lemma taylor_exp_neg {t : ℝ} (ht : 0 < t) : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 < exp (-t) := by
  have mono : StrictMonoOn (fun t => exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t => exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
        (1 - t + t ^ 2 / 2 - exp (-t)) t := by
      intro t
      have := (hasDerivAt_neg t).exp.sub ((((hasDerivAt_id t).const_sub 1).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6))
      refine this.congr_deriv ?_
      push_cast; ring
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => 1 - t + t ^ 2 / 2 - exp (-t))
      (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => ?_)
    rw [interior_Ici] at ht
    have ht0 : (0:ℝ) < t := ht
    have h1 := sum_le_exp_of_nonneg ht0.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 : 1 < (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) := by
      have e : (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
          = 1 + t ^ 3 / 6 + t ^ 4 / 12 + t ^ 5 / 12 := by ring
      rw [e]
      have := pow_pos ht0 3
      have := pow_pos ht0 4
      have := pow_pos ht0 5
      linarith
    have h3 : 0 ≤ 1 - t + t ^ 2 / 2 := by nlinarith [sq_nonneg (t - 1)]
    have h4 : 1 < (1 - t + t ^ 2 / 2) * exp t := by
      refine h2.trans_le (mul_le_mul_of_nonneg_left ?_ h3)
      linarith
    have h5 : exp (-t) < 1 - t + t ^ 2 / 2 := by
      rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos t)]
      exact h4
    linarith
  have := mono self_mem_Ici (show t ∈ Ici 0 from ht.le) ht
  norm_num at this
  linarith

/-- Equation (6). -/
lemma large_bound {a : ℝ} (ha : 0 < a) :
    v' a - 1 < exp (log 2 / a) * (1 - log 2 / a + log 2 / (3 * a ^ 2)) - 1 := by
  unfold v'
  have h1 := med'_lt_one ha
  have h2 := sub_third_lt_med ha
  have l := log_pos (one_lt_two (α := ℝ))
  have h3 : log 2 * (a - 1 / 3) / a ^ 2 < log 2 * med a / a ^ 2 := by gcongr
  have e : log 2 * (a - 1 / 3) / a ^ 2 = log 2 / a - log 2 / (3 * a ^ 2) := by
    have := ha.ne'; field_simp
  refine sub_lt_sub_right (mul_lt_mul_of_pos_left ?_ (exp_pos _)) 1
  linarith

theorem large_range {a : ℝ} (ha : 7 ≤ a) : v' a < 1 := by
  have a0 : 0 < a := by linarith
  have l := log_pos (one_lt_two (α := ℝ))
  obtain ⟨l1, l2⟩ := log_two_bounds
  set L := log 2 with hL
  have sign : 0 < a * (3 * L - 2) - L ^ 2 := by
    have h1 : 7 * (3 * L - 2) ≤ a * (3 * L - 2) := mul_le_mul_of_nonneg_right ha (by linarith)
    have h2 : L ^ 2 ≤ (7 / 10) ^ 2 := by gcongr
    linarith
  have t := taylor_exp_neg (div_pos l a0)
  have diff : (1 - L / a + (L / a) ^ 2 / 2 - (L / a) ^ 3 / 6) - (1 - L / a + L / (3 * a ^ 2))
      = L / (6 * a ^ 3) * (a * (3 * L - 2) - L ^ 2) := by
    have := a0.ne'; field_simp; ring
  have pos : 0 < L / (6 * a ^ 3) * (a * (3 * L - 2) - L ^ 2) :=
    mul_pos (div_pos l (by positivity)) sign
  have key : 1 - L / a + L / (3 * a ^ 2) < exp (-(L / a)) := by linarith
  have h := mul_lt_mul_of_pos_left key (exp_pos (L / a))
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  have := large_bound a0
  rw [← hL] at this
  linarith

/-! ### `log Γ(1+a)` near zero -/

lemma logGamma_one_add {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (log n - harmonic n) * a
      + ∑ m ∈ range n, (a / (m + 1) - log (1 + a / (m + 1)))) atTop (𝓝 (log (Gamma (1 + a)))) := by
  have h := (BohrMollerup.tendsto_log_gamma ha).add_const (log a)
  have e : log (Gamma a) + log a = log (Gamma (1 + a)) := by
    rw [add_comm 1 a, Gamma_add_one ha.ne', log_mul ha.ne' (Gamma_pos_of_pos ha).ne', add_comm]
  rw [e] at h
  refine h.congr (fun n => ?_)
  unfold BohrMollerup.logGammaSeq
  have fac : ∀ n : ℕ, log n.factorial = ∑ m ∈ range n, log (m + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul,
        log_mul (by positivity) (by positivity), add_comm, Nat.cast_succ]
  have har : (harmonic n : ℝ) = ∑ m ∈ range n, ((m:ℝ) + 1)⁻¹ := by
    unfold harmonic; push_cast; rfl
  have split : ∑ m ∈ range (n + 1), log (a + m)
      = log a + ∑ m ∈ range n, log (a + (m + 1)) := by
    rw [sum_range_succ', add_comm]; push_cast; rw [add_zero]
  have term : ∀ m ∈ range n, a / (m + 1) - log (1 + a / (m + 1))
      = a * ((m:ℝ) + 1)⁻¹ - (log (a + (m + 1)) - log (m + 1)) := by
    intro m _
    have h1 : (0:ℝ) < m + 1 := by positivity
    have h2 : (0:ℝ) < a + (m + 1) := by positivity
    rw [← log_div h2.ne' h1.ne', div_eq_mul_inv a]
    congr 2
    have := h1.ne'; field_simp; ring
  rw [sum_congr rfl term, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← har, ← fac, split]
  ring

lemma log_one_add_ge {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ log (1 + y) := by
  have h := quadratic_le_exp_of_nonneg (x := y - y ^ 2 / 2)
  rcases le_or_gt y 2 with h2 | h2
  · have h0 : 0 ≤ y - y ^ 2 / 2 := by nlinarith
    rw [le_log_iff_exp_le (by linarith)]
    have k := exp_neg_le_quadratic hy
    have l := exp_neg_le_quadratic h0
    have e := exp_bound_div_one_sub_of_interval' (x := y - y ^ 2 / 2)
    have mono : MonotoneOn (fun y => log (1 + y) - (y - y ^ 2 / 2)) (Ici 0) := by
      have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun y => log (1 + y) - (y - y ^ 2 / 2))
          (t ^ 2 / (1 + t)) t := by
        intro t ht
        have h1 : 1 + t ≠ 0 := by positivity
        have := (((hasDerivAt_id t).const_add 1).log h1).sub
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2))
        refine this.congr_deriv ?_
        simp only [id]; push_cast; field_simp; ring
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t ^ 2 / (1 + t)) (convex_Ici 0)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset (s := Ici (0:ℝ)) ht)).hasDerivWithinAt) (fun t ht => ?_)
      have : (0:ℝ) ≤ t := interior_subset (s := Ici (0:ℝ)) ht
      positivity
    have m := mono self_mem_Ici (show y ∈ Ici 0 from hy) hy
    norm_num at m
    rw [← le_log_iff_exp_le (by linarith)]
    linarith
  · have : y - y ^ 2 / 2 ≤ 0 := by nlinarith
    exact this.trans (log_nonneg (by linarith))

lemma log_sub_div_le {y : ℝ} (hy : 0 ≤ y) : log (1 + y) - y / (1 + y) ≤ y ^ 2 / 2 := by
  have mono : MonotoneOn (fun y => y ^ 2 / 2 - (log (1 + y) - y / (1 + y))) (Ici 0) := by
    have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun y => y ^ 2 / 2 - (log (1 + y) - y / (1 + y)))
        (t - t / (1 + t) ^ 2) t := by
      intro t ht
      have h1 : 1 + t ≠ 0 := by positivity
      have d := (hasDerivAt_id t).const_add 1
      have := ((hasDerivAt_pow 2 t).div_const 2).sub ((d.log h1).sub ((hasDerivAt_id t).div d h1))
      refine this.congr_deriv ?_
      simp only [id]; push_cast; field_simp; ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t - t / (1 + t) ^ 2) (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset (s := Ici (0:ℝ)) ht)).hasDerivWithinAt) (fun t ht => ?_)
    have t0 : (0:ℝ) ≤ t := interior_subset (s := Ici (0:ℝ)) ht
    exact sub_nonneg.2 (div_le_self t0 (one_le_pow₀ (by linarith)))
  have := mono self_mem_Ici (show y ∈ Ici 0 from hy) hy
  norm_num at this
  linarith

lemma sum_inv_sq_le (n : ℕ) : ∑ m ∈ range n, (1:ℝ) / ((m:ℝ) + 1) ^ 2 ≤ π ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have h' : HasSum (fun m : ℕ => (1:ℝ) / ((m:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 h
    simpa using this
  exact sum_le_hasSum _ (fun m _ => by positivity) h'

lemma logGamma_one_add_le {a : ℝ} (ha : 0 < a) :
    log (Gamma (1 + a)) ≤ -eulerMascheroniConstant * a + π ^ 2 / 12 * a ^ 2 := by
  have lim : Tendsto (fun n : ℕ => (log n - harmonic n) * a + π ^ 2 / 12 * a ^ 2) atTop
      (𝓝 (-eulerMascheroniConstant * a + π ^ 2 / 12 * a ^ 2)) := by
    refine (Tendsto.mul_const a ?_).add_const _
    exact tendsto_harmonic_sub_log.neg.congr (fun n => by ring)
  refine le_of_tendsto_of_tendsto' (logGamma_one_add ha) lim (fun n => add_le_add le_rfl ?_)
  have h : ∑ m ∈ range n, (a / (m + 1) - log (1 + a / (m + 1)))
      ≤ ∑ m ∈ range n, a ^ 2 / 2 * (1 / ((m:ℝ) + 1) ^ 2) := by
    refine sum_le_sum (fun m _ => ?_)
    have := log_one_add_ge (y := a / (m + 1)) (by positivity)
    have e : a ^ 2 / 2 * (1 / ((m:ℝ) + 1) ^ 2) = (a / (m + 1)) ^ 2 / 2 := by
      rw [div_pow]; ring
    linarith
  rw [← mul_sum] at h
  have := mul_le_mul_of_nonneg_left (sum_inv_sq_le n) (show 0 ≤ a ^ 2 / 2 by positivity)
  linarith

/-- `g(a) = log Γ(1+a)/a`. -/
noncomputable def g (a : ℝ) : ℝ := log (Gamma (1 + a)) / a

lemma g_lipschitz {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : g b - g a ≤ π ^ 2 / 12 * (b - a) := by
  have hb : 0 < b := ha.trans_le hab
  have lim := ((logGamma_one_add hb).div_const b).sub ((logGamma_one_add ha).div_const a)
  refine le_of_tendsto' lim (fun n => ?_)
  have term : ∀ m : ℕ, (b / (m + 1) - log (1 + b / (m + 1))) / b
      - (a / (m + 1) - log (1 + a / (m + 1))) / a
      ≤ (b - a) / 2 * (1 / ((m:ℝ) + 1) ^ 2) := by
    intro m
    set c : ℝ := (m:ℝ) + 1 with hc
    have c0 : 0 < c := by positivity
    set f : ℝ → ℝ := fun x => (1 / (2 * c ^ 2)) * x - (x / c - log (1 + x / c)) / x with hf
    have hd : ∀ x : ℝ, 0 < x → HasDerivAt f
        (1 / (2 * c ^ 2) - (log (1 + x / c) - (x / c) / (1 + x / c)) / x ^ 2) x := by
      intro x hx
      have h1 : 1 + x / c ≠ 0 := by positivity
      have d := (hasDerivAt_id x).div_const c
      have := ((hasDerivAt_id x).const_mul (1 / (2 * c ^ 2))).sub
        ((d.sub ((d.const_add 1).log h1)).div (hasDerivAt_id x) hx.ne')
      refine this.congr_deriv ?_
      simp only [id, Pi.sub_apply]
      have := hx.ne'; have := c0.ne'
      have : c + x ≠ 0 := by positivity
      field_simp
      ring
    have mono : MonotoneOn f (Ioi 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
        1 / (2 * c ^ 2) - (log (1 + x / c) - (x / c) / (1 + x / c)) / x ^ 2) (convex_Ioi 0)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
      have x0 : (0:ℝ) < x := interior_subset hx
      rw [sub_nonneg, div_le_iff₀ (pow_pos x0 2)]
      have := log_sub_div_le (y := x / c) (by positivity)
      have e : 1 / (2 * c ^ 2) * x ^ 2 = (x / c) ^ 2 / 2 := by rw [div_pow]; ring_nf
      linarith
    have := mono ha hb hab
    simp only [hf] at this
    have e : (b - a) / 2 * (1 / c ^ 2) = 1 / (2 * c ^ 2) * b - 1 / (2 * c ^ 2) * a := by ring_nf
    linarith
  have s := sum_le_sum (s := range n) (fun m _ => term m)
  rw [sum_sub_distrib, ← sum_div, ← sum_div, ← mul_sum] at s
  have t := mul_le_mul_of_nonneg_left (sum_inv_sq_le n) (show 0 ≤ (b - a) / 2 by linarith)
  have e : ∀ x : ℝ, 0 < x → ((log n - harmonic n) * x
      + ∑ m ∈ range n, (x / (m + 1) - log (1 + x / (m + 1)))) / x
      = (log n - harmonic n)
        + (∑ m ∈ range n, (x / (m + 1) - log (1 + x / (m + 1)))) / x := by
    intro x hx
    rw [add_div, mul_div_cancel_right₀ _ hx.ne']
  rw [e b hb, e a ha]
  linarith

/-- The derivative of `a ↦ log Γ(1+a)`. -/
noncomputable def lgd (a : ℝ) : ℝ := deriv (fun a => log (Gamma (1 + a))) a

/-- `g'(a)`. -/
noncomputable def g' (a : ℝ) : ℝ := (lgd a - g a) / a

lemma hasDerivAt_logGamma {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun a => log (Gamma (1 + a))) (lgd a) a := by
  have h : DifferentiableAt ℝ Gamma (1 + a) := by
    refine differentiableAt_Gamma (fun m h => ?_)
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have d := (h.comp a (differentiableAt_id.const_add 1)).log
    (Gamma_pos_of_pos (by linarith : 0 < 1 + a)).ne'
  exact d.hasDerivAt

lemma hasDerivAt_g {a : ℝ} (ha : 0 < a) : HasDerivAt g (g' a) a := by
  refine ((hasDerivAt_logGamma ha).div (hasDerivAt_id a) ha.ne').congr_deriv ?_
  unfold g' g; simp only [id]; have := ha.ne'; field_simp

/-- Inequality (2). -/
lemma g'_le {a : ℝ} (ha : 0 < a) : g' a ≤ π ^ 2 / 12 := by
  have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_g ha)
  have h' := h.mono_left (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun x hx => ne_of_gt hx))
  refine le_of_tendsto h' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hab : a < b := hb
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hab)]
  exact g_lipschitz ha hab.le

lemma g'_lt {a : ℝ} (ha : 0 < a) : g' a < 5 / 6 :=
  lt_of_le_of_lt (g'_le ha) (by have := pi_sq_lt_ten; linarith)

/-! ### The function `E` -/

/-- `∫₀¹ e^{-mt} t^a dt`. -/
noncomputable def Eint (a m : ℝ) : ℝ := ∫ t in (0:ℝ)..1, exp (-m * t) * t ^ a

/-- `E(a,m) = e^{-m} + m ∫₀¹ e^{-mt} t^a dt`. -/
noncomputable def E (a m : ℝ) : ℝ := exp (-m) + m * Eint a m

/-- `∂E/∂a`. -/
noncomputable def Ea (a m : ℝ) : ℝ := m * ∫ t in (0:ℝ)..1, exp (-m * t) * t ^ a * log t

/-- `∂E/∂m`. -/
noncomputable def Em (a m : ℝ) : ℝ := -(a * Eint a m)

lemma cont_int {a m : ℝ} (ha : 0 ≤ a) : Continuous (fun t => exp (-m * t) * t ^ a) :=
  (by fun_prop : Continuous (fun t => exp (-m * t))).mul
    (continuous_id.rpow_const (fun _ => Or.inr ha))

lemma Eint_pos {a m : ℝ} (ha : 0 ≤ a) : 0 < Eint a m :=
  intervalIntegral_pos_of_pos_on ((cont_int ha).intervalIntegrable _ _)
    (fun _ ht => mul_pos (exp_pos _) (rpow_pos_of_pos ht.1 _)) one_pos

lemma integral_ker_eq_E {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    (∫ t in (0:ℝ)..m, ker a t) = m ^ a * E a m / a := by
  have h : (∫ t in (0:ℝ)..m, ker (a + 1) t) = m ^ a * (m * Eint a m) := by
    have s := intervalIntegral.integral_comp_mul_left (ker (a + 1)) (a := 0) (b := 1) hm.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at s
    have e : (∫ t in (0:ℝ)..1, ker (a + 1) (m * t)) = m ^ a * Eint a m := by
      unfold Eint
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le zero_le_one] at ht
      unfold ker
      rw [add_sub_cancel_right, mul_rpow hm.le ht.1, neg_mul]; ring
    rw [e] at s
    have := hm.ne'
    field_simp at s
    linarith
  rw [integral_ker_step ha hm.le, h]
  unfold E; ring

lemma P_eq_E {a m : ℝ} (ha : 0 < a) (hm : 0 < m) : P a m = m ^ a * E a m / Gamma (1 + a) := by
  unfold P
  rw [integral_ker_eq_E ha hm, add_comm 1 a, Gamma_add_one ha.ne', div_div]

/-- `E(a,m) = a ∫₀¹ t^{a-1} e^{-mt} dt`. -/
lemma E_eq {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    E a m = a * ∫ t in (0:ℝ)..1, t ^ (a - 1) * exp (-m * t) := by
  have s := intervalIntegral.integral_comp_mul_left (ker a) (a := 0) (b := 1) hm.ne'
  rw [mul_zero, mul_one, smul_eq_mul, integral_ker_eq_E ha hm] at s
  have e : (∫ t in (0:ℝ)..1, ker a (m * t))
      = m ^ (a - 1) * ∫ t in (0:ℝ)..1, t ^ (a - 1) * exp (-m * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    unfold ker
    rw [mul_rpow hm.le ht.1, neg_mul]; ring
  rw [e, rpow_sub_one hm.ne'] at s
  have h1 := (rpow_pos_of_pos hm a).ne'
  have := hm.ne'; have := ha.ne'
  field_simp at s
  simp only [neg_mul] at s ⊢
  linarith

lemma E_ge {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) : exp (-m) ≤ E a m := by
  have := mul_nonneg hm (Eint_pos (m := m) ha).le
  unfold E; linarith

lemma E_pos {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) : 0 < E a m :=
  (exp_pos _).trans_le (E_ge ha hm)

lemma E_le_one {a m : ℝ} (ha : 0 < a) (hm : 0 < m) : E a m ≤ 1 := by
  rw [E_eq ha hm]
  have i : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 1 :=
    intervalIntegrable_rpow' (by linarith)
  have h : (∫ t in (0:ℝ)..1, t ^ (a - 1) * exp (-m * t)) ≤ ∫ t in (0:ℝ)..1, t ^ (a - 1) := by
    refine integral_mono_on_of_le_Ioo zero_le_one
      (i.mul_continuousOn (by fun_prop)) i (fun t ht => ?_)
    exact mul_le_of_le_one_right (rpow_nonneg ht.1.le _)
      (exp_le_one_iff.2 (by nlinarith [ht.1]))
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, one_rpow, zero_rpow ha.ne',
    sub_zero] at h
  have := mul_le_mul_of_nonneg_left h ha.le
  rwa [mul_one_div_cancel ha.ne'] at this

/-- The weighted mean `q = -E_m/E` lies in `(0,1)`. -/
lemma q_mean {a m : ℝ} (ha : 0 < a) (hm : 0 < m) : 0 < -Em a m / E a m ∧ -Em a m / E a m < 1 := by
  have h0 := E_pos ha.le hm.le
  unfold Em
  rw [neg_neg]
  refine ⟨div_pos (mul_pos ha (Eint_pos ha.le)) h0, ?_⟩
  rw [div_lt_one h0, E_eq ha hm]
  refine mul_lt_mul_of_pos_left ?_ ha
  have i : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * exp (-m * t)) volume 0 1 :=
    (intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)
  have j : IntervalIntegrable (fun t : ℝ => exp (-m * t) * t ^ a) volume 0 1 :=
    (cont_int ha.le).intervalIntegrable _ _
  have : 0 < ∫ t in (0:ℝ)..1, (t ^ (a - 1) * exp (-m * t) - exp (-m * t) * t ^ a) := by
    refine intervalIntegral_pos_of_pos_on (i.sub j) (fun t ht => ?_) one_pos
    have h1 : t ^ a < t ^ (a - 1) := rpow_lt_rpow_of_exponent_gt ht.1 ht.2 (by linarith)
    have := mul_lt_mul_of_pos_left h1 (exp_pos (-m * t))
    linarith
  rw [intervalIntegral.integral_sub i j] at this
  unfold Eint; linarith

lemma integrable_log_mul_rpow {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => t ^ a * log t) (Icc 0 1) := by
  refine Continuous.continuousOn ?_
  refine continuous_iff_continuousAt.2 (fun t => ?_)
  rcases eq_or_ne t 0 with rfl | ht
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, zero_rpow ha.ne', zero_mul]
    have h := tendsto_log_mul_rpow_nhdsGT_zero ha
    have : Tendsto (fun t : ℝ => |t| ^ a * log t) (𝓝[≠] 0) (𝓝 0) := by
      have h2 := h.comp (show Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝[>] 0) from
        tendsto_abs_nhdsNE_zero)
      refine h2.congr (fun t => ?_)
      simp [mul_comm]
    refine squeeze_zero_norm (fun t => ?_) (by simpa using this.norm)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg t) a)]
    exact abs_rpow_le_abs_rpow t a
  · exact (continuousAt_id.rpow_const (Or.inr ha.le)).mul (continuousAt_log ht)

lemma integral_rpow_mul_log {a : ℝ} (ha : 0 < a) :
    ∫ t in (0:ℝ)..1, t ^ a * log t = -(1 / (a + 1) ^ 2) := by
  have a1 : (0:ℝ) < a + 1 := by linarith
  set F : ℝ → ℝ := fun t => t ^ (a + 1) * log t / (a + 1) - t ^ (a + 1) / (a + 1) ^ 2 with hF
  have c : ContinuousOn F (Icc 0 1) :=
    ((integrable_log_mul_rpow a1).div_const _).sub
      ((continuous_id.rpow_const (fun _ => Or.inr a1.le)).continuousOn.div_const _)
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (t ^ a * log t) t := by
    intro t ht
    have p := hasDerivAt_rpow_const (p := a + 1) (Or.inl ht.1.ne')
    have := ((p.mul (hasDerivAt_log ht.1.ne')).div_const (a + 1)).sub (p.div_const ((a + 1) ^ 2))
    refine this.congr_deriv ?_
    rw [add_sub_cancel_right, rpow_add_one ht.1.ne']
    have := a1.ne'; have := ht.1.ne'; field_simp; ring
  have i : IntervalIntegrable (fun t : ℝ => t ^ a * log t) volume 0 1 :=
    ((integrable_log_mul_rpow ha).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one c hd i]
  simp [hF, zero_rpow a1.ne']

/-- Inequality (3). -/
lemma Ea_bounds {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    0 ≤ -Ea a m ∧ -Ea a m ≤ m / (a + 1) ^ 2 := by
  have c := integrable_log_mul_rpow ha
  have i : IntervalIntegrable (fun t : ℝ => t ^ a * log t) volume 0 1 :=
    (c.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have j : IntervalIntegrable (fun t : ℝ => exp (-m * t) * t ^ a * log t) volume 0 1 := by
    have := i.continuousOn_mul (g := fun t => exp (-m * t)) (by fun_prop)
    simpa [mul_assoc] using this
  have np : ∀ t ∈ Icc (0:ℝ) 1, t ^ a * log t ≤ 0 := fun t ht =>
    mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg ht.1 _) (log_nonpos ht.1 ht.2)
  have u : (∫ t in (0:ℝ)..1, exp (-m * t) * t ^ a * log t) ≤ ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    refine integral_mono_on zero_le_one j intervalIntegrable_const (fun t ht => ?_)
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (np t ht)
  have l : (∫ t in (0:ℝ)..1, t ^ a * log t) ≤ ∫ t in (0:ℝ)..1, exp (-m * t) * t ^ a * log t := by
    refine integral_mono_on zero_le_one i j (fun t ht => ?_)
    have h1 : exp (-m * t) ≤ 1 := exp_le_one_iff.2 (by nlinarith [ht.1])
    have := mul_le_mul_of_nonpos_right h1 (np t ht)
    rw [mul_assoc]; linarith
  rw [intervalIntegral.integral_zero] at u
  rw [integral_rpow_mul_log ha] at l
  unfold Ea
  refine ⟨by have := mul_nonpos_of_nonneg_of_nonpos hm.le u; linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left l hm.le
  have e : m / (a + 1) ^ 2 = m * (1 / (a + 1) ^ 2) := by ring
  linarith

/-- Differentiation of `∫₀¹ e^{-M(x) t} t^{p(x)} dt`. -/
lemma hasDerivAt_Eint_comp {x c : ℝ} {p M M' : ℝ → ℝ} (hp : ∀ y, HasDerivAt p c y)
    (hc : |c| ≤ 1) (hpx : 0 < p x) (hM : ∀ᶠ y in 𝓝 x, HasDerivAt M (M' y) y ∧ |M' y| ≤ 1) :
    HasDerivAt (fun y => Eint (p y) (M y))
      (∫ t in (0:ℝ)..1, exp (-M x * t) * t ^ p x * (c * log t - M' x * t)) x ∧
    IntervalIntegrable (fun t => exp (-M x * t) * t ^ p x * (c * log t - M' x * t)) volume 0 1 := by
  have hMx := hM.self_of_nhds
  have pc : ContinuousAt p x := (hp x).continuousAt
  have nb : ∀ᶠ y in 𝓝 x, p x / 2 < p y ∧ |M y| < |M x| + 1 ∧
      HasDerivAt M (M' y) y ∧ |M' y| ≤ 1 := by
    have h1 := pc.eventually (lt_mem_nhds (by linarith : p x / 2 < p x))
    have h2 := hMx.1.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one |M x|))
    filter_upwards [h1, h2, hM] with y a b d using ⟨a, b, d.1, d.2⟩
  set p0 := p x / 2 with hp0
  have p00 : 0 < p0 := by positivity
  set C := |M x| + 1 with hC
  set bound : ℝ → ℝ := fun t => exp C * (|t ^ p0 * log t| + 1) with hb
  have meas : ∀ y : ℝ, 0 ≤ p y →
      AEStronglyMeasurable (fun t => exp (-M y * t) * t ^ p y) (volume.restrict (uIoc 0 1)) :=
    fun y hy => (cont_int hy).aestronglyMeasurable
  have bint : IntervalIntegrable bound volume 0 1 := by
    have h : IntervalIntegrable (fun t : ℝ => t ^ p0 * log t) volume 0 1 :=
      ((integrable_log_mul_rpow p00).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    exact (h.norm.add intervalIntegrable_const).const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y t => exp (-M y * t) * t ^ p y)
    (F' := fun y t => exp (-M y * t) * t ^ p y * (c * log t - M' y * t))
    (x₀ := x) (a := 0) (b := 1) (bound := bound) nb
    (by
      filter_upwards [nb] with y hy using meas y (by linarith [hy.1]))
    ((cont_int hpx.le).intervalIntegrable _ _)
    (by
      refine (meas x hpx.le).mul ?_
      exact ((measurable_log.const_mul c).sub
        (measurable_id.const_mul (M' x))).aestronglyMeasurable)
    (by
      refine Eventually.of_forall (fun t ht y hy => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      obtain ⟨h1, h2, _, h4⟩ := hy
      have t0 := ht.1
      have e1 : exp (-M y * t) ≤ exp C := by
        refine exp_le_exp.2 ?_
        have : -M y * t ≤ |M y| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) t0.le
        have := mul_le_of_le_one_right (abs_nonneg (M y)) ht.2
        linarith
      have e2 : t ^ p y ≤ t ^ p0 := rpow_le_rpow_of_exponent_ge t0 ht.2 h1.le
      have e3 : t ^ p0 ≤ 1 := rpow_le_one t0.le ht.2 p00.le
      have e4 : |c * log t - M' y * t| ≤ |log t| + 1 := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc
        · rw [abs_mul, abs_of_pos t0]
          exact (mul_le_of_le_one_left t0.le h4).trans ht.2
      have q0 : 0 ≤ t ^ p y := rpow_nonneg t0.le _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg q0, hb]
      dsimp only
      rw [mul_assoc]
      refine mul_le_mul e1 ?_ (mul_nonneg q0 (abs_nonneg _)) (exp_pos _).le
      refine (mul_le_mul e2 e4 (abs_nonneg _) (rpow_nonneg t0.le _)).trans ?_
      rw [abs_mul, abs_of_nonneg (rpow_nonneg t0.le p0), mul_add, mul_one]
      exact add_le_add le_rfl e3)
    bint
    (by
      refine Eventually.of_forall (fun t ht y hy => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have d1 := ((hy.2.2.1.neg.mul_const t).exp)
      have d2 := (hp y).const_rpow ht.1
      refine (d1.mul d2).congr_deriv ?_
      simp only [Pi.neg_apply]; ring)
  exact ⟨key.2, key.1⟩

lemma hasDerivAt_E_a {a m : ℝ} (ha : 0 < a) : HasDerivAt (fun a => E a m) (Ea a m) a := by
  have h := (hasDerivAt_Eint_comp (x := a) (c := 1) (p := id) (M := fun _ => m) (M' := fun _ => 0)
    (fun y => hasDerivAt_id y) (by simp) ha
    (Eventually.of_forall (fun y => ⟨hasDerivAt_const y m, by simp⟩))).1
  refine ((h.const_mul m).const_add (exp (-m))).congr_deriv ?_
  unfold Ea
  congr 1
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp

lemma Eint_parts {a m : ℝ} (ha : 0 < a) :
    (a + 1) * Eint a m - m * Eint (a + 1) m = exp (-m) := by
  have a1 : (0:ℝ) < a + 1 := by linarith
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => exp (-m * t) * t ^ (a + 1))
      ((a + 1) * (exp (-m * t) * t ^ a) - m * (exp (-m * t) * t ^ (a + 1))) t := by
    intro t ht
    have := (((hasDerivAt_id t).const_mul (-m)).exp).mul
      (hasDerivAt_rpow_const (p := a + 1) (Or.inl ht.1.ne'))
    refine this.congr_deriv ?_
    rw [add_sub_cancel_right]; simp only [id]; ring
  have i1 : IntervalIntegrable (fun t => (a + 1) * (exp (-m * t) * t ^ a)) volume 0 1 :=
    ((cont_int ha.le).intervalIntegrable _ _).const_mul _
  have i2 : IntervalIntegrable (fun t => m * (exp (-m * t) * t ^ (a + 1))) volume 0 1 :=
    ((cont_int a1.le).intervalIntegrable _ _).const_mul _
  have := integral_eq_sub_of_hasDerivAt_of_le zero_le_one (cont_int a1.le).continuousOn hd
    (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, zero_rpow a1.ne', one_rpow, mul_one, mul_one, mul_zero,
    sub_zero] at this
  exact this

lemma hasDerivAt_E_m {a m : ℝ} (ha : 0 < a) : HasDerivAt (fun m => E a m) (Em a m) m := by
  have h := hasDerivAt_Eint_comp (x := m) (c := 0) (p := fun _ => a) (M := id) (M' := fun _ => 1)
    (fun y => hasDerivAt_const y a) (by simp) ha
    (Eventually.of_forall (fun y => ⟨hasDerivAt_id y, by simp⟩))
  have v : (∫ t in (0:ℝ)..1, exp (-id m * t) * t ^ a * (0 * log t - 1 * t))
      = -Eint (a + 1) m := by
    unfold Eint
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    simp only [id, rpow_add_of_nonneg ht.1 ha.le zero_le_one, rpow_one]; ring
  have h1 := h.1
  rw [v] at h1
  refine (((hasDerivAt_neg m).exp).add ((hasDerivAt_id m).mul h1)).congr_deriv ?_
  unfold Em
  have := Eint_parts (m := m) ha
  simp only [id]; linear_combination this

/-- The total derivative of `a ↦ E(a, m(a))`. -/
lemma hasDerivAt_E_med {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x => E x (med x)) (Ea a (med a) + Em a (med a) * med' a) a := by
  have hM : ∀ᶠ y in 𝓝 a, HasDerivAt med (med' y) y ∧ |med' y| ≤ 1 := by
    filter_upwards [Ioi_mem_nhds ha] with y hy
    refine ⟨hasDerivAt_med hy, ?_⟩
    rw [abs_of_pos (med'_pos hy)]; exact (med'_lt_one hy).le
  have h := hasDerivAt_Eint_comp (x := a) (c := 1) (p := id) (M := med) (M' := med')
    (fun y => hasDerivAt_id y) (by simp) ha hM
  have h1 := h.1
  have m0 := med_pos ha
  have split : (∫ t in (0:ℝ)..1, exp (-med a * t) * t ^ id a * (1 * log t - med' a * t))
      = (∫ t in (0:ℝ)..1, exp (-med a * t) * t ^ a * log t) - med' a * Eint (a + 1) (med a) := by
    have j : IntervalIntegrable (fun t : ℝ => exp (-med a * t) * t ^ a * log t) volume 0 1 := by
      have i : IntervalIntegrable (fun t : ℝ => t ^ a * log t) volume 0 1 :=
        ((integrable_log_mul_rpow ha).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      have := i.continuousOn_mul (g := fun t => exp (-med a * t)) (by fun_prop)
      simpa [mul_assoc] using this
    have k : IntervalIntegrable (fun t => med' a * (exp (-med a * t) * t ^ (a + 1))) volume 0 1 :=
      ((cont_int (by linarith : (0:ℝ) ≤ a + 1)).intervalIntegrable _ _).const_mul _
    unfold Eint
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub j k]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    simp only [id, rpow_add_of_nonneg ht.1 ha.le zero_le_one, rpow_one]; ring
  rw [split] at h1
  have := (((hasDerivAt_med ha).neg.exp).add ((hasDerivAt_med ha).mul h1))
  refine this.congr_deriv ?_
  unfold Ea Em
  have p := Eint_parts (m := med a) ha
  simp only [id, Pi.neg_apply]; linear_combination (med' a) * p

/-! ### Identity (4) -/

lemma median_E {a : ℝ} (ha : 0 < a) : med a ^ a * E a (med a) = Gamma (1 + a) / 2 := by
  have h := P_med ha
  rw [P_eq_E ha (med_pos ha), div_eq_iff (Gamma_pos_of_pos (by linarith : 0 < 1 + a)).ne'] at h
  linarith

lemma log_median {a : ℝ} (ha : 0 < a) :
    a * log (med a) + log (E a (med a)) = log (Gamma (1 + a)) - log 2 := by
  have m0 := med_pos ha
  have h := congrArg log (median_E ha)
  rwa [log_mul (rpow_pos_of_pos m0 _).ne' (E_pos ha.le m0.le).ne', log_rpow m0,
    log_div (Gamma_pos_of_pos (by linarith : 0 < 1 + a)).ne' two_ne_zero] at h

/-- Equation (4), multiplied out: here `v'/v = m'/m - log 2/a²`. -/
theorem identity_four {a : ℝ} (ha : 0 < a) :
    (a - med a * (-Em a (med a) / E a (med a))) * (v' a / v a)
      = a * g' a + log (E a (med a)) / a - Ea a (med a) / E a (med a)
        + log 2 * med a * (-Em a (med a) / E a (med a)) / a ^ 2 := by
  have m0 := med_pos ha
  have E0 := (E_pos (a := a) ha.le m0.le).ne'
  have d1 := ((hasDerivAt_id a).mul ((hasDerivAt_med ha).log m0.ne')).add
    ((hasDerivAt_E_med ha).log E0)
  have d2 := (hasDerivAt_logGamma ha).sub_const (log 2)
  have eq : (fun x => x * log (med x) + log (E x (med x)))
      =ᶠ[𝓝 a] fun x => log (Gamma (1 + x)) - log 2 := by
    filter_upwards [Ioi_mem_nhds ha] with x hx using log_median hx
  have key := d1.unique (d2.congr_of_eventuallyEq eq)
  simp only [id] at key
  have lm := log_median ha
  have vv : v' a / v a = med' a / med a - log 2 / a ^ 2 := by
    unfold v' v
    have := (exp_pos (log 2 / a)).ne'; have := m0.ne'; have := ha.ne'
    field_simp
  have gd : a * g' a = lgd a - log (Gamma (1 + a)) / a := by
    unfold g' g; have := ha.ne'; field_simp
  have lg : lgd a = log (med a) + a * (med' a / med a)
      + (Ea a (med a) + Em a (med a) * med' a) / E a (med a) := by
    rw [← key]; ring
  have lG : log (Gamma (1 + a)) = a * log (med a) + log (E a (med a)) + log 2 := by linarith
  rw [vv, gd, lg, lG]
  have := m0.ne'; have := ha.ne'
  field_simp
  ring

/-! ### The small range `a ≤ 1/10` -/

/-- For `j = 1, 3` the function `e^{-log 2/a} a^{-j}` increases on `(0, 1/10]`. -/
lemma exp_div_pow_mono {j : ℕ} (hj : j = 1 ∨ j = 3) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1 / 10) : exp (-(log 2) / a) / a ^ j ≤ exp (-(log 2) / b) / b ^ j := by
  have b0 : 0 < b := ha.trans_le hab
  obtain ⟨l1, _⟩ := log_two_bounds
  have j3 : (j:ℝ) ≤ 3 := by rcases hj with h | h <;> rw [h] <;> norm_num
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have key : (j:ℝ) * (log b - log a) ≤ log 2 * (b - a) / (a * b) := by
    have h1 : log b - log a ≤ (b - a) / a := by
      rw [← log_div b0.ne' ha.ne']
      have := log_le_sub_one_of_pos (div_pos b0 ha)
      have e : (b - a) / a = b / a - 1 := by rw [sub_div, div_self ha.ne']
      linarith
    refine (mul_le_mul_of_nonneg_left h1 j0).trans ?_
    have e : log 2 * (b - a) / (a * b) = (log 2 / b) * ((b - a) / a) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by linarith) ha.le)
    rw [le_div_iff₀ b0]
    have := mul_le_mul j3 hb b0.le (by norm_num : (0:ℝ) ≤ 3)
    linarith
  have val : ∀ x : ℝ, 0 < x → exp (-(log 2) / x) / x ^ j = exp (-(log 2) / x - j * log x) := by
    intro x hx
    rw [exp_sub, exp_nat_mul, exp_log hx]
  rw [val a ha, val b b0]
  refine exp_le_exp.2 ?_
  have e : log 2 * (b - a) / (a * b) = -(log 2) / b - -(log 2) / a := by
    have := ha.ne'; have := b0.ne'; field_simp; ring
  linarith

lemma exp_at_tenth : exp (-(log 2) / (1 / 10)) = 1 / 1024 := by
  have e : -(log 2) / (1 / 10) = -((10:ℕ) * log 2) := by push_cast; ring
  rw [e, exp_neg, exp_nat_mul, exp_log two_pos]; norm_num

/-- `x₀ = (2/3) e^{-log 2/a}`. -/
noncomputable def x0 (a : ℝ) : ℝ := 2 / 3 * exp (-(log 2) / a)

lemma x0_pos (a : ℝ) : 0 < x0 a := mul_pos (by norm_num) (exp_pos _)

lemma x0_bounds {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) :
    x0 a ≤ 1 / 1536 ∧ x0 a / a ≤ 5 / 768 ∧ x0 a / a ^ 3 ≤ 125 / 192 := by
  have h1 := exp_div_pow_mono (j := 1) (Or.inl rfl) ha ha1 le_rfl
  have h3 := exp_div_pow_mono (j := 3) (Or.inr rfl) ha ha1 le_rfl
  rw [exp_at_tenth] at h1 h3
  rw [pow_one, pow_one] at h1
  have e0 : exp (-(log 2) / a) ≤ 1 / 1024 := by
    have h := (div_le_iff₀ ha).1 h1
    have : 1 / 1024 / (1 / 10) * a ≤ (1:ℝ) / 1024 := by
      norm_num; linarith
    linarith
  unfold x0
  refine ⟨by linarith, ?_, ?_⟩
  · rw [mul_div_assoc]; norm_num at h1 ⊢; linarith
  · rw [mul_div_assoc]; norm_num at h3 ⊢; linarith

/-- `log(2 P(a, x₀)) > 449a/6400`. -/
lemma log_two_P_x0 {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) :
    449 * a / 6400 < log (2 * P a (x0 a)) := by
  have x00 := x0_pos a
  have G0 := Gamma_pos_of_pos (by linarith : 0 < 1 + a)
  have E0 := E_pos (a := a) ha.le x00.le
  have val : 2 * P a (x0 a) = (2 / 3) ^ a * E a (x0 a) / Gamma (1 + a) := by
    have h : x0 a ^ a = (2 / 3) ^ a * (1 / 2) := by
      unfold x0
      rw [mul_rpow (by norm_num) (exp_pos _).le, ← exp_mul, div_mul_cancel₀ _ ha.ne', exp_neg,
        exp_log two_pos, one_div]
    rw [P_eq_E ha x00, h]; ring
  have r0 : (0:ℝ) < (2 / 3) ^ a := rpow_pos_of_pos (by norm_num) _
  rw [val, log_div (mul_pos r0 E0).ne' G0.ne', log_mul r0.ne' E0.ne', log_rpow (by norm_num)]
  have l23 : log (2 / 3) = -log (3 / 2) := by rw [← log_inv]; norm_num
  have h32 := log_three_halves
  have hE : -x0 a ≤ log (E a (x0 a)) := by
    have := log_le_log (exp_pos _) (E_ge ha.le x00.le)
    rwa [log_exp] at this
  have hG := logGamma_one_add_le ha
  have hg := gamma_gt
  have hp := pi_sq_lt_ten
  have xa := (x0_bounds ha ha1).2.1
  rw [div_le_iff₀ ha] at xa
  rw [l23]
  have c1 : π ^ 2 / 12 * a ^ 2 ≤ 5 / 6 * a ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have c2 : 5 / 6 * a ^ 2 ≤ 1 / 12 * a := by nlinarith
  have c3 : 57 / 100 * a < eulerMascheroniConstant * a := mul_lt_mul_of_pos_right hg ha
  have c4 : a * log (3 / 2) < a * (41 / 100) := mul_lt_mul_of_pos_left h32 ha
  linarith

lemma med_lt_x0 {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) : med a < x0 a := by
  refine (med_lt_iff ha (x0_pos a).le).2 ?_
  have h := log_two_P_x0 ha ha1
  have P0 : 0 ≤ P a (x0 a) := by
    have h0 : P a 0 = 0 := by unfold P; rw [intervalIntegral.integral_same, zero_div]
    have := P_strictMono ha le_rfl (x0_pos a)
    linarith
  have lpos : 0 < log (2 * P a (x0 a)) := lt_trans (by positivity) h
  have := (log_pos_iff (by linarith)).1 lpos
  linarith

/-- `v < 2/3` and the inequalities (5). -/
lemma small_bounds {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) :
    v a < 2 / 3 ∧ med a < 2 / 3 * exp (-(log 2) / a) ∧ med a < 1 / 1536 ∧
      med a / a < 5 / 768 ∧ med a / a ^ 3 < 125 / 192 ∧ exp (med a) < 2 := by
  have h := med_lt_x0 ha ha1
  obtain ⟨b1, b2, b3⟩ := x0_bounds ha ha1
  have hm : med a < 1 / 1536 := h.trans_le b1
  refine ⟨?_, h, hm, (div_lt_div_of_pos_right h ha).trans_le b2,
    (div_lt_div_of_pos_right h (pow_pos ha 3)).trans_le b3, ?_⟩
  · unfold v
    have := mul_lt_mul_of_pos_left h (exp_pos (log 2 / a))
    unfold x0 at this
    rw [mul_left_comm, neg_div, ← exp_add, add_neg_cancel, exp_zero, mul_one] at this
    exact this
  · have h1 : exp (med a) < exp (log 2) := by
      refine exp_lt_exp.2 (hm.trans ?_)
      have := log_two_bounds.1
      linarith
    rwa [exp_log two_pos] at h1

theorem small_range {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) : v' a < 2000 / 2289 := by
  obtain ⟨hv, _, _, hma, hma3, hexp⟩ := small_bounds ha ha1
  have m0 := med_pos ha
  have v0 : 0 < v a := mul_pos (exp_pos _) m0
  have E0 := E_pos (a := a) ha.le m0.le
  obtain ⟨q0, q1⟩ := q_mean ha m0
  have key := identity_four ha
  set m := med a with hm
  set q := -Em a m / E a m with hq
  set N := a * g' a + log (E a m) / a - Ea a m / E a m + log 2 * m * q / a ^ 2 with hN
  clear_value N q m
  -- upper bound for `N/a`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 5 / 6 + 10 / 768 + 7 / 10 * (125 / 192) := ⟨_, rfl⟩
  have NM : N ≤ a * M := by
    have t1 : a * g' a ≤ a * (5 / 6) := mul_le_mul_of_nonneg_left (g'_lt ha).le ha.le
    have t2 : log (E a m) / a ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (log_nonpos E0.le (E_le_one ha m0)) ha.le
    have t3 : -(Ea a m / E a m) ≤ a * (10 / 768) := by
      have h1 := (Ea_bounds ha m0).2
      have h2 : exp (-m) ≤ E a m := E_ge ha.le m0.le
      have h3 : -(Ea a m / E a m) ≤ (m / (a + 1) ^ 2) * exp m := by
        rw [← neg_div, div_le_iff₀ E0]
        refine h1.trans ?_
        have : 1 ≤ exp m * E a m := by
          have := mul_le_mul_of_nonneg_left h2 (exp_pos m).le
          rwa [← exp_add, add_neg_cancel, exp_zero] at this
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by positivity) this
      have h4 : m / (a + 1) ^ 2 ≤ m := div_le_self m0.le (one_le_pow₀ (by linarith))
      have h5 : m ≤ a * (5 / 768) := by
        rw [div_lt_iff₀ ha] at hma; linarith
      have h6 := mul_le_mul (h4.trans h5) hexp.le (exp_pos _).le (by positivity)
      linarith
    have t4 : log 2 * m * q / a ^ 2 ≤ a * (7 / 10 * (125 / 192)) := by
      have l0 := (log_pos (one_lt_two (α := ℝ))).le
      have h1 : log 2 * m * q ≤ log 2 * m :=
        mul_le_of_le_one_right (mul_nonneg l0 m0.le) q1.le
      have h2 : m ≤ a ^ 3 * (125 / 192) := by
        rw [div_lt_iff₀ (pow_pos ha 3)] at hma3; linarith
      have h3 : log 2 * m ≤ 7 / 10 * (a ^ 3 * (125 / 192)) :=
        mul_le_mul log_two_bounds.2.le h2 m0.le (by norm_num)
      rw [div_le_iff₀ (pow_pos ha 2)]
      have e : a * (7 / 10 * (125 / 192)) * a ^ 2 = 7 / 10 * (a ^ 3 * (125 / 192)) := by ring
      linarith
    have e : a * M = a * (5 / 6) + a * (10 / 768) + a * (7 / 10 * (125 / 192)) := by
      rw [hM]; ring
    linarith
  -- lower bound for `a - m q`
  have den : a * (1 - 5 / 768) ≤ a - m * q := by
    have h1 : m * q ≤ m := mul_le_of_le_one_right m0.le q1.le
    rw [div_lt_iff₀ ha] at hma
    linarith
  have den0 : 0 < a - m * q := lt_of_lt_of_le (mul_pos ha (by norm_num)) den
  have M0 : 0 < M := by rw [hM]; norm_num
  have vq : v' a / v a ≤ M / (1 - 5 / 768) := by
    have h1 : v' a / v a = N / (a - m * q) := by
      rw [eq_div_iff den0.ne', mul_comm]; exact key
    rw [h1, div_le_div_iff₀ den0 (by norm_num)]
    have := mul_le_mul_of_nonneg_left den M0.le
    nlinarith only [NM, this]
  rw [div_le_iff₀ v0] at vq
  have C0 : 0 < M / (1 - 5 / 768) := div_pos M0 (by norm_num)
  have h2 := vq.trans_lt (mul_lt_mul_of_pos_left hv C0)
  have e : M / (1 - 5 / 768) * (2 / 3) = 2000 / 2289 := by rw [hM]; norm_num
  linarith

end LyonGammaMedian
