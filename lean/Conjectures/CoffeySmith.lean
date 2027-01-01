import Conjectures.CoffeySmith.Integral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Coffey–Smith conjecture is false

`germ z = log (z / (1 - z) * ζ (1 / (1 - z)))` with `germ 0 = 0`, and `coeff n` is its `n`th Taylor
coefficient at `0` (these coefficients are real, `coeff_eq`). Smith's conjecture asserts that for
every `ε > 0` one has `coeff n = O(n ^ (-1/2 + ε))` and that each of the sets
`coeff n > n ^ (-1/2 - ε)` and `coeff n < -n ^ (-1/2 - ε)` contains a positive fraction of the
positive integers. `coffey_smith_conjecture_false` refutes this conjunction.

* Under the Riemann hypothesis, the sum of `coeff n ^ 2` over `N ≤ n ≤ 2N` is
  `O(N ^ (-1/2) log² (N + 2))` (`dyadic_energy_bound_sq`), so for `0 < ε < 1/4` the set
  `n ^ (-1/2 - ε) < |coeff n|` has density zero (`density_zero`).
* A bound `coeff n = O(n ^ A)` implies the Riemann hypothesis (`riemannHypothesis_of_coeff_bound`).

The proof under the Riemann hypothesis works with the power series on circles of radius `1 - 1/N`
and does not use boundary values or the Riemann–von Mangoldt formula.
-/

open Complex Metric Set MeasureTheory Filter Topology
open ErdosTuranConjugacyClassOrders (zetaE)
open scoped Nat

namespace CoffeySmith

/-- The function whose Taylor coefficients Smith studies, with its value `0` at `0`. -/
noncomputable def germ (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.log ((z / (1 - z)) * riemannZeta (1 / (1 - z)))

/-- The `n`th Taylor coefficient of `germ` at `0`. It is real, see `coeff_eq`. -/
noncomputable def coeff (n : ℕ) : ℝ := (iteratedDeriv n germ 0 / (n ! : ℂ)).re

/-- `(s - 1) ζ(s)` at `s = 1 / (1 - z)`. -/
noncomputable def diskZeta (z : ℂ) : ℂ := zetaE (1 - z)⁻¹

lemma half_lt_re_inv {z : ℂ} (hz : ‖z‖ < 1) : 1 / 2 < ((1 - z)⁻¹).re := by
  have h1 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have h2 : (1 : ℂ) - z ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hz
    exact lt_irrefl _ hz
  have h3 := normSq_pos.2 h2
  rw [inv_re, lt_div_iff₀ h3]
  rw [normSq_apply] at h1 ⊢
  simp only [sub_re, sub_im, one_re, one_im]
  nlinarith

lemma one_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) - z ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at hz
  exact lt_irrefl _ hz

lemma diskZeta_zero : diskZeta 0 = 1 := by simp [diskZeta, zetaE_one]

lemma germ_eq_log {z : ℂ} (hz : ‖z‖ < 1) : germ z = Complex.log (diskZeta z) := by
  unfold germ
  split_ifs with h
  · rw [h, diskZeta_zero, Complex.log_one]
  have h1 := one_sub_ne_zero hz
  have h2 : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp; ring
  have h3 : (1 - z)⁻¹ ≠ 1 := fun hc => by
    rw [inv_eq_one, sub_eq_self] at hc
    exact h hc
  rw [diskZeta, zetaE_eq_mul_zeta (by linarith [half_lt_re_inv hz]) h3, h2, one_div]

lemma hasDerivAt_diskZeta {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt diskZeta (deriv zetaE (1 - z)⁻¹ * (1 - z)⁻¹ ^ 2) z := by
  have h1 := one_sub_ne_zero hz
  have h2 : HasDerivAt (fun w : ℂ => (1 - w)⁻¹) ((1 - z)⁻¹ ^ 2) z := by
    refine (((hasDerivAt_id z).const_sub 1).inv h1).congr_deriv ?_
    simp [inv_pow]
  exact (zetaE_diffAt (by linarith [half_lt_re_inv hz])).hasDerivAt.comp z h2

lemma analyticOnNhd_diskZeta : AnalyticOnNhd ℂ diskZeta (ball 0 1) :=
  DifferentiableOn.analyticOnNhd (fun _ hz =>
    (hasDerivAt_diskZeta (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt)
    isOpen_ball

lemma germ_eventuallyEq : germ =ᶠ[𝓝 0] fun z => Complex.log (diskZeta z) := by
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
  exact germ_eq_log (mem_ball_zero_iff.1 hz)

lemma analyticAt_germ : AnalyticAt ℂ germ 0 := by
  have h := analyticOnNhd_diskZeta 0 (mem_ball_self one_pos)
  refine (h.clog ?_).congr germ_eventuallyEq.symm
  rw [diskZeta_zero]
  exact one_mem_slitPlane

lemma im_iteratedDeriv_zero (n : ℕ) : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f 0 →
    (∀ᶠ x : ℝ in 𝓝 0, (f x).im = 0) → (iteratedDeriv n f 0).im = 0 := by
  induction n with
  | zero =>
    intro f _ h
    simpa using h.self_of_nhds
  | succ n ih =>
    intro f hf h
    rw [iteratedDeriv_succ']
    refine ih hf.deriv ?_
    have h1 : ∀ᶠ x : ℝ in 𝓝 0, AnalyticAt ℂ f x := by
      have : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using continuous_ofReal.tendsto 0
      exact this.eventually hf.eventually_analyticAt
    filter_upwards [h1, h.eventually_nhds] with x hx hx0
    have h2 := imCLM.hasFDerivAt.comp_hasDerivAt x hx.differentiableAt.hasDerivAt.comp_ofReal
    have h3 : HasDerivAt (fun y : ℝ => (f y).im) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hx0
    exact h2.unique h3

lemma zetaE_im_ofReal (x : ℝ) (hx : 1 / 16 < x) : (zetaE x).im = 0 := by
  rcases eq_or_ne x 1 with rfl | h1
  · simp [zetaE_one]
  have h2 : (x : ℂ) ≠ 1 := by exact_mod_cast h1
  rw [zetaE_eq_mul_zeta (by simpa using hx) h2]
  apply conj_eq_iff_im.1
  rw [map_mul, map_sub, conj_ofReal, map_one, ← riemannZeta_conj, conj_ofReal]

/-- The Taylor coefficients of `germ` are real. -/
theorem coeff_eq (n : ℕ) : iteratedDeriv n germ 0 / (n ! : ℂ) = (coeff n : ℂ) := by
  have h : (iteratedDeriv n germ 0).im = 0 := by
    refine im_iteratedDeriv_zero n analyticAt_germ ?_
    have h0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using continuous_ofReal.tendsto 0
    have h1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < (diskZeta x).re := by
      have h2 : ContinuousAt (fun z => (diskZeta z).re) 0 :=
        continuous_re.continuousAt.comp
          (analyticOnNhd_diskZeta 0 (mem_ball_self one_pos)).continuousAt
      exact h0.eventually (h2.eventually (lt_mem_nhds (by simp [diskZeta_zero])))
    filter_upwards [h0.eventually germ_eventuallyEq, h1,
      Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
      with x hx hpos hxI
    have h3 : (diskZeta x).im = 0 := by
      have h4 : (1 - (x : ℂ))⁻¹ = (((1 - x)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [diskZeta, h4]
      refine zetaE_im_ofReal _ ?_
      rw [inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (by linarith [hxI.2])]
      linarith [hxI.1]
    rw [hx, log_im, arg_eq_zero_iff]
    exact ⟨hpos.le, h3⟩
  have him : (iteratedDeriv n germ 0 / (n ! : ℂ)).im = 0 := by
    rw [div_natCast_im, h, zero_div]
  exact Complex.ext (by simp [coeff]) (by simpa using him)

lemma norm_coeff (n : ℕ) : ‖iteratedDeriv n germ 0 / (n ! : ℂ)‖ = |coeff n| := by
  rw [coeff_eq, norm_real, Real.norm_eq_abs]

/-- Under RH, `germ` continues holomorphically to the unit disk. -/
lemma exists_log (hRH : RiemannHypothesis) : ∃ L : ℂ → ℂ,
    (∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt L ((1 - z)⁻¹ ^ 2 * logDeriv zetaE (1 - z)⁻¹) z) ∧ L =ᶠ[𝓝 0] germ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hne : ∀ z ∈ ball (0 : ℂ) 1, diskZeta z ≠ 0 := fun z hz =>
    zetaE_ne_zero_of_RH hRH (half_lt_re_inv (mem_ball_zero_iff.1 hz))
  have hd : DifferentiableOn ℂ (logDeriv diskZeta) (ball 0 1) := fun z hz =>
    ((analyticOnNhd_diskZeta z hz).deriv.differentiableAt.div
      (analyticOnNhd_diskZeta z hz).differentiableAt (hne z hz)).differentiableWithinAt
  obtain ⟨H, hH⟩ := hd.isExactOn_ball
  set L : ℂ → ℂ := fun z => H z - H 0 with hL
  have hLd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (logDeriv diskZeta z) z := fun z hz =>
    (hH z hz).sub_const _
  have hL0 : L 0 = 0 := by simp [hL]
  have hexp : ∀ z ∈ ball (0 : ℂ) 1, diskZeta z = cexp (L z) := by
    have hk : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => diskZeta z * cexp (-L z)) 0 z := by
      intro z hz
      refine ((analyticOnNhd_diskZeta z hz).differentiableAt.hasDerivAt.mul
        (hLd z hz).neg.cexp).congr_deriv ?_
      have := hne z hz
      rw [logDeriv_apply]
      field_simp
      ring
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun x hx => (hk x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hk x hx).deriv) hz h0
    rw [hL0, neg_zero, Complex.exp_zero, mul_one, diskZeta_zero] at this
    calc diskZeta z = diskZeta z * cexp (-L z) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = cexp (L z) := by rw [this, one_mul]
  refine ⟨L, fun z hz => (hLd z hz).congr_deriv ?_, ?_⟩
  · rw [logDeriv_apply, (hasDerivAt_diskZeta (mem_ball_zero_iff.1 hz)).deriv, logDeriv_apply,
      diskZeta]
    ring
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖L z‖ < 1 := by
    have h2 : ContinuousAt (fun z => ‖L z‖) 0 := (hLd 0 h0).continuousAt.norm
    exact h2.eventually (gt_mem_nhds (by simp [hL0]))
  filter_upwards [h1, germ_eventuallyEq, ball_mem_nhds (0 : ℂ) one_pos] with z hz hg hzb
  have h3 := abs_lt.1 ((abs_im_le_norm (L z)).trans_lt hz)
  have h4 := Real.pi_gt_three
  rw [hg, hexp z hzb, Complex.log_exp (by linarith) (by linarith)]

/-- Bessel's inequality for the Taylor coefficients on a circle. -/
lemma bessel {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (S : Finset ℕ) :
    ∑ n ∈ S, (‖iteratedDeriv n h 0 / (n ! : ℂ)‖ * r ^ n) ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ‖h (circleMap 0 r θ)‖ ^ 2 := by
  have hπ := Real.pi_pos
  have hab : -Real.pi < Real.pi := by linarith
  set f : ℝ → ℂ := fun θ => h (circleMap 0 r θ) with hf
  have hmem : ∀ θ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ => by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hfc : Continuous f :=
    hh.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
  have hL2 : MemLp f 2 (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hfc.continuousOn (s := Icc (-Real.pi) Real.pi))
    exact MemLp.of_bound hfc.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hM x (Ioc_subset_Icc_self hx))
  have hcoef : ∀ n : ℕ, fourierCoeffOn hab f n =
      iteratedDeriv n h 0 / (n ! : ℂ) * (r : ℂ) ^ n := by
    intro n
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    have hC := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := 0) (R := r)
      (f := h) hr0 n (hh.mono hsub)
    set g : ℝ → ℂ := fun θ => cexp (-(n * θ * I)) * f θ with hg
    have hint : (∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • h z) =
        (I / (r : ℂ) ^ n) * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h2 : cexp (-(n * θ * I)) = (cexp (θ * I) ^ n)⁻¹ := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg, mul_assoc]
      have h3 : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
      simp only [deriv_circleMap, sub_zero, smul_eq_mul, hg, hf, h2]
      simp only [circleMap, zero_add]
      rw [mul_pow, pow_succ (cexp _) n]
      field_simp
      ring
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ
      have h1 : cexp (-(n * ((θ + 2 * Real.pi : ℝ) : ℂ) * I)) = cexp (-(n * θ * I)) := by
        rw [show -(n * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
          -(n * θ * I) + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have h2 : f (θ + 2 * Real.pi) = f θ := by
        simp only [hf, periodic_circleMap 0 r θ]
      simp only [hg, h1, h2]
    have hshift : ∫ θ in (0 : ℝ)..2 * Real.pi, g θ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
      have := hper.intervalIntegral_add_eq 0 (-Real.pi)
      rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
    have hgv : ∫ θ in (-Real.pi)..Real.pi, g θ =
        2 * Real.pi * (iteratedDeriv n h 0 / (n ! : ℂ)) * (r : ℂ) ^ n := by
      rw [hint, hshift, smul_eq_mul] at hC
      have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      field_simp at hC ⊢
      linear_combination hC
    rw [fourierCoeffOn_eq_integral]
    have h1 : ∫ x in (-Real.pi)..Real.pi,
        fourier (-(n : ℤ)) (x : AddCircle (Real.pi - -Real.pi)) • f x =
        ∫ θ in (-Real.pi)..Real.pi, g θ := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hg, fourier_coe_apply, smul_eq_mul]
      congr 2
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
      push_cast
      field_simp
      ring
    rw [h1, hgv, Complex.real_smul]
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    push_cast
    field_simp
    ring
  have hsum := hasSum_sq_fourierCoeffOn hab hL2
  have h1 := sum_le_hasSum (S.map Nat.castEmbedding) (fun _ _ => sq_nonneg _) hsum
  rw [Finset.sum_map] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (h1.trans_eq ?_)
  · rw [Nat.castEmbedding_apply, hcoef, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr0.le]
  · rw [smul_eq_mul, show Real.pi - -Real.pi = 2 * Real.pi by ring]

lemma quarter_le_pow {N : ℕ} (hN : 12 ≤ N) : (1 / 4 : ℝ) ≤ (1 - 1 / (N : ℝ)) ^ N := by
  have hN' : (12 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  push_cast at hN' ⊢
  have hk : (0 : ℝ) < k := by linarith
  have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    have h2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (k : ℝ)) |>.trans'
      (le_of_eq (add_comm _ _))) k
    rw [← Real.exp_nat_mul, mul_one_div_cancel hk.ne'] at h2
    linarith [Real.exp_one_lt_d9]
  have h3 : (1 - 1 / ((k : ℝ) + 1)) = (1 + 1 / (k : ℝ))⁻¹ := by
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h4 : (11 / 12 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 1) := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hN'
    linarith
  have h5 : (1 / 3 : ℝ) ≤ (1 - 1 / ((k : ℝ) + 1)) ^ k := by
    rw [h3, inv_pow, one_div]
    exact inv_anti₀ (by positivity) h1
  rw [pow_succ]
  have := mul_le_mul h5 h4 (by norm_num) (le_trans (by norm_num) h5)
  linarith

lemma one_le_log_add_two {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.log (x + 2) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- Under RH: `∑_{n ≤ 2N} n² c_n² = O(N^{3/2} log² (N + 2))`. -/
theorem weighted_head_bound (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Finset.Icc 1 (2 * N), (n : ℝ) ^ 2 * coeff n ^ 2 ≤
      C * ((N : ℝ) * Real.sqrt N) * Real.log (N + 2) ^ 2 := by
  obtain ⟨C, hC, hms⟩ := meanSquare hRH
  obtain ⟨L, hLd, hLg⟩ := exists_log hRH
  have hLdo : DifferentiableOn ℂ L (ball 0 1) := fun z hz =>
    (hLd z hz).differentiableAt.differentiableWithinAt
  have hdL : DifferentiableOn ℂ (deriv L) (ball 0 1) :=
    ((hLdo.analyticOnNhd isOpen_ball).deriv).differentiableOn
  have hc : ∀ n : ℕ, ‖iteratedDeriv n (deriv L) 0 / (n ! : ℂ)‖ =
      ((n + 1 : ℕ) : ℝ) * |coeff (n + 1)| := by
    intro n
    have h1 : iteratedDeriv n (deriv L) 0 = iteratedDeriv (n + 1) germ 0 := by
      rw [← iteratedDeriv_succ']
      exact hLg.iteratedDeriv_eq (n + 1)
    have h2 : iteratedDeriv (n + 1) germ 0 / (n ! : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (iteratedDeriv (n + 1) germ 0 / ((n + 1) ! : ℂ)) := by
      have h3 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have h4 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [Nat.factorial_succ]; push_cast; field_simp
    rw [h1, h2, norm_mul, RCLike.norm_natCast, norm_coeff]
  set W : ℕ → ℝ := fun N => (N : ℝ) * Real.sqrt N * Real.log (N + 2) ^ 2 with hW
  have hW1 : ∀ N : ℕ, 1 ≤ N → 1 ≤ W N := by
    intro N hN
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_sqrt.2 h1))
      (one_le_pow₀ (one_le_log_add_two h1))
  set C1 : ℝ := 256 * (2 * Real.pi)⁻¹ * C * 4 with hC1
  set C2 : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ℝ) ^ 2 * coeff n ^ 2 with hC2
  have hC10 : 0 < C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C1 + C2, by positivity, fun N hN => ?_⟩
  rw [mul_assoc (C1 + C2)]
  change _ ≤ (C1 + C2) * W N
  rcases lt_or_ge N 12 with h12 | h12
  · have h1 : ∑ n ∈ Finset.Icc 1 (2 * N), (n : ℝ) ^ 2 * coeff n ^ 2 ≤ C2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun _ _ _ => by positivity
    have h2 := le_mul_of_one_le_right (show 0 ≤ C1 + C2 by positivity) (hW1 N hN)
    linarith
  have hN' : (12 : ℝ) ≤ N := by exact_mod_cast h12
  have hNpos : (0 : ℝ) < N := by linarith
  set r : ℝ := 1 - 1 / (N : ℝ) with hr
  have hrN : 1 / (N : ℝ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hN'
  have hrN0 : 0 < 1 / (N : ℝ) := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr11 : 11 / 12 ≤ r := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have hb := bessel hdL hr0 hr1 (Finset.range (2 * N))
  have hint : ∫ θ in (-Real.pi)..Real.pi, ‖deriv L (circleMap 0 r θ)‖ ^ 2 =
      ∫ θ in (-Real.pi)..Real.pi, ‖sPt r θ ^ 2 * logDeriv zetaE (sPt r θ)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h1 : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
    simp only [(hLd _ h1).deriv, sPt]
  rw [hint] at hb
  have hms' := hms r hr11 hr1
  have h1r : 1 - r = 1 / (N : ℝ) := by rw [hr]; ring
  rw [h1r] at hms'
  have hlog : Real.log (6 / (1 / (N : ℝ))) ≤ 2 * Real.log (N + 2) := by
    rw [div_div_eq_mul_div, div_one]
    have h1 : 6 * (N : ℝ) ≤ (N + 2) ^ 2 := by nlinarith
    refine (Real.log_le_log (by positivity) h1).trans_eq ?_
    rw [Real.log_pow]; norm_num
  have hlog0 : 0 ≤ Real.log (6 / (1 / (N : ℝ))) := by
    refine Real.log_nonneg ?_
    rw [div_div_eq_mul_div, div_one]; linarith
  have hms'' : ∫ θ in (-Real.pi)..Real.pi, ‖sPt r θ ^ 2 * logDeriv zetaE (sPt r θ)‖ ^ 2 ≤
      C * 4 * W N := by
    refine hms'.trans ?_
    have h2 := pow_le_pow_left₀ hlog0 hlog 2
    have h3 : Real.sqrt (1 / (N : ℝ)) = (Real.sqrt N)⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    have h4 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
    have h5 : C * Real.log (6 / (1 / (N : ℝ))) ^ 2 / (1 / (N : ℝ) * Real.sqrt (1 / (N : ℝ))) =
        C * Real.log (6 / (1 / (N : ℝ))) ^ 2 * ((N : ℝ) * Real.sqrt N) := by
      rw [h3]; field_simp
    rw [h5]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le)
      (by positivity)).trans_eq ?_
    rw [hW]; ring
  have hq := quarter_le_pow h12
  rw [← hr] at hq
  have hlow : ∀ n ∈ Finset.range (2 * N),
      (((n + 1 : ℕ) : ℝ) ^ 2 * coeff (n + 1) ^ 2) / 256 ≤
        (‖iteratedDeriv n (deriv L) 0 / (n ! : ℂ)‖ * r ^ n) ^ 2 := by
    intro n hn
    rw [Finset.mem_range] at hn
    have h1 : (1 / 16 : ℝ) ≤ r ^ n := by
      have h2 : r ^ (2 * N) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le hn.le
      have h3 := pow_le_pow_left₀ (by norm_num) hq 2
      rw [← pow_mul, mul_comm] at h3
      linarith
    have h4 := pow_le_pow_left₀ (by norm_num) h1 2
    rw [hc, mul_pow, mul_pow, sq_abs, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) h4) (by positivity)
  have hsum := (Finset.sum_le_sum hlow).trans hb
  rw [← Finset.sum_div] at hsum
  have hre : ∑ n ∈ Finset.range (2 * N), ((n + 1 : ℕ) : ℝ) ^ 2 * coeff (n + 1) ^ 2 =
      ∑ n ∈ Finset.Icc 1 (2 * N), (n : ℝ) ^ 2 * coeff n ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun n _ => by rw [add_comm 1 n]
  rw [hre, div_le_iff₀ (by norm_num)] at hsum
  have h6 := mul_le_mul_of_nonneg_left hms'' (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)
  have h7 : C1 * W N = (2 * Real.pi)⁻¹ * (C * 4 * W N) * 256 := by rw [hC1]; ring
  have h8 : C1 * W N ≤ (C1 + C2) * W N :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC20)
      (le_trans zero_le_one (hW1 N hN))
  linarith

/-- Under RH the dyadic square mass of the coefficients is `O(N^{-1/2} log² (N + 2))`. -/
theorem dyadic_energy_bound_sq (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Finset.Icc N (2 * N), coeff n ^ 2 ≤
      C * (Real.sqrt N)⁻¹ * Real.log (N + 2) ^ 2 := by
  obtain ⟨C, hC, h⟩ := weighted_head_bound hRH
  refine ⟨C, hC, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ 2 * ∑ n ∈ Finset.Icc N (2 * N), coeff n ^ 2 ≤
      C * ((N : ℝ) * Real.sqrt N) * Real.log (N + 2) ^ 2 := by
    refine le_trans ?_ (h N hN)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hN)
        fun _ _ _ => by positivity)
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hNpos.le h2 2) (sq_nonneg _)
  have h3 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have h4 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have h5 : C * ((N : ℝ) * Real.sqrt N) * Real.log (N + 2) ^ 2 =
      (N : ℝ) ^ 2 * (C * (Real.sqrt N)⁻¹ * Real.log (N + 2) ^ 2) := by
    have h6 : Real.sqrt N = (N : ℝ) * (Real.sqrt N)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ h4.ne', ← sq, h3]
    nth_rewrite 1 [h6]
    ring
  rw [h5] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- The dyadic estimate (1) of the written proof. -/
theorem dyadic_energy_bound (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ Finset.Icc N (2 * N), coeff n ^ 2 ≤
      C * (N : ℝ) ^ ((-1 : ℝ) / 2) * Real.log (N + 2) ^ 3 := by
  obtain ⟨C, hC, h⟩ := dyadic_energy_bound_sq hRH
  refine ⟨C, hC, fun N hN => (h N (by omega)).trans ?_⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h2 : (N : ℝ) ^ ((-1 : ℝ) / 2) = (Real.sqrt N)⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [h2]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_log_add_two h1) (by norm_num)) (by positivity)

lemma sqrt_block (N j : ℕ) (hN : 1 ≤ N) :
    (Real.sqrt ((2 ^ j * N : ℕ) : ℝ))⁻¹ * Real.log (((2 ^ j * N : ℕ) : ℝ) + 2) ^ 2 ≤
      (Real.sqrt N)⁻¹ * Real.log (N + 2) ^ 2 *
        (((j : ℝ) + 1) ^ 2 * (Real.sqrt 2)⁻¹ ^ j) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Real.sqrt ((2 ^ j * N : ℕ) : ℝ) = Real.sqrt 2 ^ j * Real.sqrt N := by
    push_cast
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.log (((2 ^ j * N : ℕ) : ℝ) + 2) ≤ ((j : ℝ) + 1) * Real.log (N + 2) := by
    have h3 : ((2 ^ j * N : ℕ) : ℝ) + 2 ≤ 2 ^ j * ((N : ℝ) + 2) := by
      push_cast
      have h4 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    refine (Real.log_le_log (by positivity) h3).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by linarith)) (Nat.cast_nonneg _)) le_rfl
  have h5 : 0 ≤ Real.log (((2 ^ j * N : ℕ) : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ ((2 ^ j * N : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)
  rw [h1, mul_inv, inv_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h2 2) (by positivity)).trans_eq ?_
  ring

lemma summable_poly_geom (k : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun j : ℕ => ((j : ℝ) + 2) ^ k * ρ ^ j := by
  have h2 : Summable fun j : ℕ => (j : ℝ) ^ k * ρ ^ j :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg h0.le])
  have h3 := ((summable_nat_add_iff 2).2 h2).mul_right (ρ ^ 2)⁻¹
  refine h3.congr fun j => ?_
  rw [pow_add]; push_cast
  field_simp

/-- A sum over `[1, 2^m N)` split into dyadic blocks. -/
lemma sum_Ico_dyadic (g : ℕ → ℝ) (N m : ℕ) :
    ∑ n ∈ Finset.Ico N (2 ^ m * N), g n =
      ∑ j ∈ Finset.range m, ∑ n ∈ Finset.Ico (2 ^ j * N) (2 ^ (j + 1) * N), g n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Under RH the tail of the coefficient square mass is `O(N^{-1/2} log² (N + 2))`. -/
theorem tail_bound (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    Summable (fun n => coeff (n + N) ^ 2) ∧
      ∑' n, coeff (n + N) ^ 2 ≤ C * (Real.sqrt N)⁻¹ * Real.log (N + 2) ^ 2 := by
  obtain ⟨C, hC, h⟩ := dyadic_energy_bound_sq hRH
  set ρ : ℝ := (Real.sqrt 2)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ (by
    rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hs : Summable fun j : ℕ => ((j : ℝ) + 2) ^ 2 * ρ ^ j := summable_poly_geom 2 hρ0 hρ1
  set S : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) ^ 2 * ρ ^ j with hS
  have hS0 : 0 < S := hs.tsum_pos (fun _ => by positivity) 0 (by positivity)
  refine ⟨C * S, by positivity, fun N hN => ?_⟩
  set B : ℝ := (Real.sqrt N)⁻¹ * Real.log (N + 2) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hpart : ∀ m : ℕ, ∑ n ∈ Finset.range m, coeff (n + N) ^ 2 ≤ C * S * B := by
    intro m
    have h1 : ∑ n ∈ Finset.range m, coeff (n + N) ^ 2 ≤
        ∑ n ∈ Finset.Ico N (2 ^ m * N), coeff n ^ 2 := by
      have h2 : ∑ n ∈ Finset.range m, coeff (n + N) ^ 2 =
          ∑ n ∈ Finset.Ico N (N + m), coeff n ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact Finset.sum_congr rfl fun n _ => by rw [add_comm n N]
      rw [h2]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right ?_)
        fun _ _ _ => sq_nonneg _
      have h3 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have h4 := Nat.mul_le_mul_right N h3
      have h5 := Nat.le_mul_of_pos_right m hN
      rw [add_mul, one_mul] at h4
      omega
    refine h1.trans ?_
    rw [sum_Ico_dyadic]
    have h2 : ∀ j ∈ Finset.range m,
        ∑ n ∈ Finset.Ico (2 ^ j * N) (2 ^ (j + 1) * N), coeff n ^ 2 ≤
          C * B * (((j : ℝ) + 2) ^ 2 * ρ ^ j) := by
      intro j _
      have h3 : 1 ≤ 2 ^ j * N := Nat.one_le_iff_ne_zero.2
        (mul_ne_zero (pow_ne_zero _ two_ne_zero) (by omega))
      have h4 : ∑ n ∈ Finset.Ico (2 ^ j * N) (2 ^ (j + 1) * N), coeff n ^ 2 ≤
          ∑ n ∈ Finset.Icc (2 ^ j * N) (2 * (2 ^ j * N)), coeff n ^ 2 := by
        rw [show 2 ^ (j + 1) * N = 2 * (2 ^ j * N) by ring]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
          fun _ _ _ => sq_nonneg _
      refine h4.trans ((h _ h3).trans ?_)
      rw [mul_assoc, mul_assoc C]
      refine mul_le_mul_of_nonneg_left ((sqrt_block N j hN).trans ?_) hC.le
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hB0
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum, mul_right_comm C S]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
  have hsum : Summable (fun n => coeff (n + N) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hpart
  refine ⟨hsum, ?_⟩
  rw [mul_assoc (C * S)]
  exact Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hpart

/-- Under RH, `∑ n ^ (2α) c_n²` converges for every `α < 1/4` (statement (19)). -/
theorem summable_weighted (hRH : RiemannHypothesis) {α : ℝ} (hα : α < 1 / 4) :
    Summable fun n : ℕ => (n : ℝ) ^ (2 * α) * coeff n ^ 2 := by
  obtain ⟨C, hC, h⟩ := dyadic_energy_bound_sq hRH
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ (2 * α) * coeff n ^ 2 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by rw [hg]; positivity
  set ρ : ℝ := (2 : ℝ) ^ (2 * α) * (Real.sqrt 2)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_eq_rpow, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set K : ℝ := max 1 ((2 : ℝ) ^ (2 * α)) with hK
  set b : ℕ → ℝ := fun j => K * C * Real.log 3 ^ 2 * (((j : ℝ) + 2) ^ 2 * ρ ^ j) with hb
  have hbs : Summable b := (summable_poly_geom 2 hρ0 hρ1).mul_left _
  have hb0 : ∀ j, 0 ≤ b j := fun j => by rw [hb]; positivity
  have hblock : ∀ j : ℕ, ∑ n ∈ Finset.Ico (2 ^ j * 1) (2 ^ (j + 1) * 1), g n ≤ b j := by
    intro j
    rw [mul_one, mul_one]
    have h1 : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        g n ≤ (K * ((2 : ℝ) ^ (2 * α)) ^ j) * coeff n ^ 2 := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h2 : ((2 : ℝ) ^ (2 * α)) ^ j = ((2 : ℝ) ^ j) ^ (2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast 2 j,
          ← Real.rpow_mul two_pos.le, mul_comm]
      have hlo : (2 : ℝ) ^ j ≤ n := by exact_mod_cast hn.1
      have hhi : (n : ℝ) ≤ 2 * 2 ^ j := by
        rw [pow_succ, mul_comm] at hn
        exact_mod_cast hn.2.le
      rw [h2]
      rcases le_or_gt 0 (2 * α) with hs | hs
      · refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hhi hs).trans ?_
        rw [Real.mul_rpow two_pos.le (by positivity)]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlo hs.le).trans ?_
        exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), coeff n ^ 2 ≤
        ∑ n ∈ Finset.Icc (2 ^ j) (2 * 2 ^ j), coeff n ^ 2 := by
      rw [pow_succ']
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
        fun _ _ _ => sq_nonneg _
    have h3 := h2.trans (h _ Nat.one_le_two_pow)
    have h4 := sqrt_block 1 j le_rfl
    simp only [mul_one, Nat.cast_one, Real.sqrt_one, inv_one, one_mul] at h4
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at h4
    rw [mul_assoc C] at h3
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 hC.le)
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
    have h6 : ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h7 : b j = K * ((2 : ℝ) ^ (2 * α)) ^ j *
        (C * (Real.log 3 ^ 2 * (((j : ℝ) + 2) ^ 2 * (Real.sqrt 2)⁻¹ ^ j))) := by
      rw [hb, hρ]; simp only [mul_pow]; ring
    rw [h7]
    gcongr
  refine summable_of_sum_range_le hg0 (c := g 0 + ∑' j, b j) fun m => ?_
  have h1 : ∑ n ∈ Finset.range m, g n ≤ ∑ n ∈ Finset.range (2 ^ m), g n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 Nat.lt_two_pow_self.le) fun _ _ _ => hg0 _
  have h2 : ∑ n ∈ Finset.range (2 ^ m), g n = g 0 + ∑ n ∈ Finset.Ico 1 (2 ^ m * 1), g n := by
    rw [mul_one, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.two_pow_pos m)]
  rw [h2, sum_Ico_dyadic] at h1
  exact h1.trans (add_le_add le_rfl
    ((Finset.sum_le_sum fun j _ => hblock j).trans (hbs.sum_le_tsum _ fun j _ => hb0 j)))

/-- A polynomial bound on the coefficients implies the Riemann hypothesis (section 6). -/
theorem riemannHypothesis_of_coeff_bound (A : ℕ) (C : ℝ) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → |coeff n| ≤ C * (n : ℝ) ^ A) : RiemannHypothesis := by
  set a : ℕ → ℂ := fun n => (coeff n : ℂ) with ha
  have hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable fun n => ‖a n‖ * ρ ^ n := by
    intro ρ h0 h1
    have h2 : Summable fun n : ℕ => C * ((n : ℝ) ^ A * ρ ^ n) :=
      (summable_pow_mul_geometric_of_norm_lt_one A
        (by rwa [Real.norm_of_nonneg h0])).mul_left C
    refine Summable.of_norm_bounded_eventually_nat h2 ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (by positivity), ha, norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h n hn) (by positivity)
  set P : ℂ → ℂ := fun z => ∑' n, a n * z ^ n with hP
  have hPd : DifferentiableOn ℂ P (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨ρ, hzρ, hρ1⟩ := exists_between hz
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hzρ.le
    have h1 : DifferentiableOn ℂ P (ball 0 ρ) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (hsum ρ hρ0 hρ1)
        (fun n => (by fun_prop : Differentiable ℂ fun z : ℂ => a n * z ^ n).differentiableOn)
        isOpen_ball fun n w hw => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _) (norm_nonneg _)
    exact (h1.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzρ))).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hPan : AnalyticOnNhd ℂ P (ball 0 1) := hPd.analyticOnNhd isOpen_ball
  have hPg : P =ᶠ[𝓝 0] germ := by
    obtain ⟨δ, hδ, hgan⟩ := analyticAt_germ.exists_ball_analyticOnNhd
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
    have := Complex.hasSum_taylorSeries_on_ball hgan.differentiableOn hz
    refine Eq.trans (tsum_congr fun n => ?_) this.tsum_eq
    simp only [ha, ← coeff_eq, sub_zero, smul_eq_mul]
    ring
  have hexp : EqOn (fun z => cexp (P z)) diskZeta (ball 0 1) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => (hPan z hz).cexp) analyticOnNhd_diskZeta
      (convex_ball (0 : ℂ) 1).isPreconnected h0 ?_
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), diskZeta z ≠ 0 :=
      (analyticOnNhd_diskZeta 0 h0).continuousAt.eventually_ne (by simp [diskZeta_zero])
    filter_upwards [hPg, germ_eventuallyEq, h1] with z hz hg hne
    rw [hz, hg, Complex.exp_log hne]
  -- no zeros to the right of the critical line
  have hright : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs h1 hz
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hz1 : ‖1 - s⁻¹‖ < 1 := by
      have h2 : 1 - s⁻¹ = (s - 1) / s := by field_simp
      rw [h2, norm_div, div_lt_one (norm_pos_iff.2 hs0)]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [sub_re, sub_im, one_re, one_im, sub_zero]
      nlinarith
    have h3 := hexp (mem_ball_zero_iff.2 hz1)
    simp only [diskZeta, sub_sub_cancel, inv_inv] at h3
    rw [zetaE_eq_mul_zeta (by linarith) h1, hz, mul_zero] at h3
    exact Complex.exp_ne_zero _ h3
  intro s hz htriv h1
  have hlt : s.re < 1 := by
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hc) hz
  rcases lt_trichotomy s.re (1 / 2) with h2 | h2 | h2
  swap
  · exact h2
  swap
  · exact absurd hz (hright s h2 h1)
  exfalso
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  rcases lt_or_ge 0 s.re with h3 | h3
  · have h4 : ∀ n : ℕ, s ≠ -n := fun n hn => by
      rw [hn] at h3
      simp at h3
      linarith [n.cast_nonneg (α := ℝ)]
    have h5 := riemannZeta_one_sub h4 h1
    rw [hz, mul_zero] at h5
    refine hright (1 - s) (by simp; linarith) (fun hc => hs0 ?_) h5
    rwa [sub_eq_self] at hc
  · set w : ℂ := 1 - s with hw
    have hwre : 1 ≤ w.re := by simp [hw]; linarith
    have hw1 : w ≠ 1 := by
      rw [hw]; intro hc; rw [sub_eq_self] at hc; exact hs0 hc
    have hwn : ∀ n : ℕ, w ≠ -n := fun n hn => by
      rw [hn] at hwre
      simp at hwre
      linarith [n.cast_nonneg (α := ℝ)]
    have h5 := riemannZeta_one_sub hwn hw1
    rw [show 1 - w = s by rw [hw]; ring, hz] at h5
    have h6 : Complex.cos (Real.pi * w / 2) ≠ 0 := by
      intro hc
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hc
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have h7 : w = 2 * k + 1 := by
        have : (Real.pi : ℂ) * w = Real.pi * (2 * k + 1) := by linear_combination 2 * hk
        exact mul_left_cancel₀ hpi this
      have h8 : s = -2 * (k : ℂ) := by
        rw [hw] at h7; linear_combination -h7
      have h9 : (0 : ℤ) ≤ k := by
        have := congrArg Complex.re h8
        simp at this
        have h10 : (0 : ℝ) ≤ k := by linarith
        exact_mod_cast h10
      have h11 : k ≠ 0 := by
        rintro rfl
        exact hs0 (by simpa using h8)
      obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      exact htriv ⟨n, by rw [h8, hn]; push_cast; ring⟩
    have hpi2 : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_)
      (Complex.Gamma_ne_zero_of_re_pos (by linarith))) h6)
      (riemannZeta_ne_zero_of_one_le_re hwre) h5.symm
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => hpi2 h.1

/-- Arias de Reyna's criterion (statement (3)): RH holds if and only if `∑ c_n²` converges. -/
theorem riemannHypothesis_iff_summable_coeff_sq :
    RiemannHypothesis ↔ Summable fun n => coeff n ^ 2 := by
  constructor
  · intro hRH
    refine (summable_weighted hRH (α := 0) (by norm_num)).congr fun n => ?_
    rw [mul_zero, Real.rpow_zero, one_mul]
  · intro h
    have h1 := h.tendsto_atTop_zero.eventually_le_const zero_lt_one
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine riemannHypothesis_of_coeff_bound 0 1 N fun n hn => ?_
    rw [pow_zero, mul_one]
    exact (sq_le_one_iff_abs_le_one _).1 (hN n hn)

/-- Under RH the Parseval sum in (18) satisfies the modulus bound (17), here with `log²` in place
of `log³`. The boundary function of the written proof is not constructed. -/
theorem translation_modulus (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    Summable (fun n : ℕ => coeff n ^ 2 * ‖cexp (n * h * I) - 1‖ ^ 2) ∧
      ∑' n : ℕ, coeff n ^ 2 * ‖cexp (n * h * I) - 1‖ ^ 2 ≤
        C * Real.sqrt h * (1 + Real.log (1 / h)) ^ 2 := by
  obtain ⟨C1, hC1, hhead⟩ := weighted_head_bound hRH
  obtain ⟨C2, hC2, htail⟩ := tail_bound hRH
  refine ⟨(3 * C1 + 4 * C2) * 4, by positivity, fun h hh hh1 => ?_⟩
  set N : ℕ := ⌈1 / h⌉₊ with hN
  have h1h : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
  have hNle : 1 / h ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ N := by exact_mod_cast h1h.trans hNle
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN2 : (N : ℝ) ≤ 2 / h := by
    have : 2 / h = 1 / h + 1 / h := by ring
    linarith
  set f : ℕ → ℝ := fun n => coeff n ^ 2 * ‖cexp (n * h * I) - 1‖ ^ 2 with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by rw [hf]; positivity
  have hexp : ∀ n : ℕ, ‖cexp (n * h * I) - 1‖ ≤ min (n * h) 2 := by
    intro n
    have h2 : (n : ℂ) * h * I = I * ((n * h : ℝ) : ℂ) := by push_cast; ring
    rw [h2]
    refine le_min ?_ ?_
    · refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := n * h)).trans_eq ?_
      rw [Real.norm_of_nonneg (by positivity)]
    · refine (norm_sub_le _ _).trans_eq ?_
      rw [mul_comm, norm_exp_ofReal_mul_I, norm_one]; norm_num
  have hfsq : ∀ n, f n ≤ coeff n ^ 2 * min (n * h) 2 ^ 2 := fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hexp n) 2) (sq_nonneg _)
  obtain ⟨hts, htb⟩ := htail N hN1
  have hfs : Summable fun n => f (n + N) := by
    refine Summable.of_nonneg_of_le (fun n => hf0 _) (fun n => ?_) (hts.mul_left 4)
    refine (hfsq _).trans ?_
    rw [mul_comm (4 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have := pow_le_pow_left₀ (le_min (by positivity) (by norm_num))
      (min_le_right (((n + N : ℕ) : ℝ) * h) 2) 2
    linarith
  have hsum : Summable f := (summable_nat_add_iff N).1 hfs
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add N]
  set ℓ : ℝ := Real.log (N + 2) with hℓ
  set q : ℝ := Real.sqrt h with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hh
  have hqq : q ^ 2 = h := Real.sq_sqrt hh.le
  have hsN : (Real.sqrt N)⁻¹ ≤ q := by
    rw [← Real.sqrt_inv, hq]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div, div_le_iff₀ hNpos]
    rw [div_le_iff₀ hh] at hNle
    linarith
  have htailf : ∑' n, f (n + N) ≤ 4 * C2 * q * ℓ ^ 2 := by
    have h2 : ∑' n, f (n + N) ≤ ∑' n, 4 * coeff (n + N) ^ 2 := by
      refine hfs.tsum_le_tsum (fun n => ?_) (hts.mul_left 4)
      refine (hfsq _).trans ?_
      rw [mul_comm (4 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := pow_le_pow_left₀ (le_min (by positivity) (by norm_num))
        (min_le_right (((n + N : ℕ) : ℝ) * h) 2) 2
      linarith
    rw [tsum_mul_left] at h2
    have h3 : C2 * (Real.sqrt N)⁻¹ * ℓ ^ 2 ≤ C2 * q * ℓ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsN hC2.le) (sq_nonneg _)
    linarith
  have hheadf : ∑ n ∈ Finset.range N, f n ≤ 3 * C1 * q * ℓ ^ 2 := by
    have h2 : ∑ n ∈ Finset.range N, f n ≤
        h ^ 2 * ∑ n ∈ Finset.Icc 1 (2 * N), (n : ℝ) ^ 2 * coeff n ^ 2 := by
      have h3 : ∀ n ∈ Finset.range N, f n ≤ h ^ 2 * ((n : ℝ) ^ 2 * coeff n ^ 2) := by
        intro n _
        refine (hfsq n).trans ?_
        have := pow_le_pow_left₀ (le_min (by positivity) (by norm_num))
          (min_le_left ((n : ℝ) * h) 2) 2
        refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans_eq ?_
        ring
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h4 : ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * coeff n ^ 2 =
          ∑ n ∈ (Finset.range N).erase 0, (n : ℝ) ^ 2 * coeff n ^ 2 :=
        (Finset.sum_erase _ (by simp)).symm
      rw [h4]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
      rw [Finset.mem_erase, Finset.mem_range] at hn
      rw [Finset.mem_Icc]
      omega
    have h5 : h ^ 2 * ((N : ℝ) * Real.sqrt N) ≤ 3 * q := by
      have h6 : h * N ≤ 2 := by
        rw [le_div_iff₀ hh] at hN2; linarith
      have h7 : q * Real.sqrt N ≤ 3 / 2 := by
        rw [hq, ← Real.sqrt_mul hh.le, Real.sqrt_le_left (by norm_num)]
        nlinarith
      have h8 : h ^ 2 * ((N : ℝ) * Real.sqrt N) = q * ((h * N) * (q * Real.sqrt N)) := by
        rw [show h ^ 2 = h * q ^ 2 by rw [hqq]; ring]; ring
      rw [h8, mul_comm 3 q]
      refine mul_le_mul_of_nonneg_left ?_ hq0.le
      refine (mul_le_mul h6 h7 (by positivity) (by norm_num)).trans_eq (by norm_num)
    refine h2.trans ((mul_le_mul_of_nonneg_left (hhead N hN1) (sq_nonneg _)).trans ?_)
    have h9 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ C1 * ℓ ^ 2 by positivity)
    rw [← hℓ]
    linarith
  have hℓb : ℓ ≤ 2 * (1 + Real.log (1 / h)) := by
    have h2 : (N : ℝ) + 2 ≤ 4 * (1 / h) := by linarith
    refine (Real.log_le_log (by positivity) h2).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; linarith
    have h4 := Real.log_nonneg h1h
    linarith
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have h10 := pow_le_pow_left₀ hℓ0 hℓb 2
  have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ (3 * C1 + 4 * C2) * q by positivity)
  linarith

/-- The number of elements of `S` in `[1, M]`. -/
noncomputable def count (S : Set ℕ) (M : ℕ) : ℕ := (S ∩ Icc 1 M).ncard

/-- `S` has natural density zero. -/
def HasDensityZero (S : Set ℕ) : Prop :=
  Tendsto (fun M : ℕ => (count S M : ℝ) / M) atTop (𝓝 0)

/-- The positive integers with `|c_n| > n^{-1/2-ε}`. -/
def largeAbs (ε : ℝ) : Set ℕ := {n | 1 ≤ n ∧ (n : ℝ) ^ ((-1 : ℝ) / 2 - ε) < |coeff n|}

/-- The positive integers with `c_n > n^{-1/2-ε}`. -/
def positiveLarge (ε : ℝ) : Set ℕ := {n | 1 ≤ n ∧ (n : ℝ) ^ ((-1 : ℝ) / 2 - ε) < coeff n}

/-- The positive integers with `c_n < -n^{-1/2-ε}`. -/
def negativeLarge (ε : ℝ) : Set ℕ := {n | 1 ≤ n ∧ coeff n < -(n : ℝ) ^ ((-1 : ℝ) / 2 - ε)}

lemma positiveLarge_subset (ε : ℝ) : positiveLarge ε ⊆ largeAbs ε := fun _ hn =>
  ⟨hn.1, hn.2.trans_le (le_abs_self _)⟩

lemma negativeLarge_subset (ε : ℝ) : negativeLarge ε ⊆ largeAbs ε := fun _ hn =>
  ⟨hn.1, lt_of_lt_of_le (lt_neg_of_lt_neg hn.2) (neg_le_abs _)⟩

/-- Statement (20): the count of large coefficients in a dyadic block. -/
theorem dyadic_count_bound (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc N (2 * N)).filter
          fun n : ℕ => (n : ℝ) ^ ((-1 : ℝ) / 2 - ε) < |coeff n|).card : ℝ) ≤
        C * (N : ℝ) ^ (1 / 2 + 2 * ε) * Real.log (N + 2) ^ 2 := by
  classical
  obtain ⟨C, hC, h⟩ := dyadic_energy_bound_sq hRH
  refine ⟨(2 : ℝ) ^ (1 + 2 * ε) * C, by positivity, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set F := (Finset.Icc N (2 * N)).filter
    fun n : ℕ => (n : ℝ) ^ ((-1 : ℝ) / 2 - ε) < |coeff n| with hF
  set δ : ℝ := (2 * (N : ℝ)) ^ (-(1 + 2 * ε)) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : ∀ n ∈ F, δ ≤ coeff n ^ 2 := by
    intro n hn
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h2 : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn.1.2
    have h3 := pow_le_pow_left₀ (by positivity) hn.2.le 2
    rw [sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      show ((-1 : ℝ) / 2 - ε) * ((2 : ℕ) : ℝ) = -(1 + 2 * ε) by push_cast; ring] at h3
    exact (Real.rpow_le_rpow_of_nonpos hn0 h2 (by linarith)).trans h3
  have h4 : (F.card : ℝ) * δ ≤ C * (Real.sqrt N)⁻¹ * Real.log (N + 2) ^ 2 := by
    refine le_trans ?_ (h N hN)
    rw [← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum F _ δ h1).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => sq_nonneg _)
  rw [← le_div_iff₀ hδ0] at h4
  refine h4.trans_eq ?_
  have h5 : (N : ℝ) ^ (1 / 2 + 2 * ε) = (N : ℝ) ^ (1 + 2 * ε) * (Real.sqrt N)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
    congr 1; ring
  rw [hδ, Real.rpow_neg (by positivity), div_inv_eq_mul,
    Real.mul_rpow two_pos.le hNpos.le, h5]
  ring

/-- Statement (2): under RH the number of `n ≤ M` with `|c_n| > n^{-1/2-ε}` is
`O(M^{1/2+2ε} log² (M+2))`. -/
theorem count_bound (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (count (largeAbs ε) M : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + 2 * ε) * Real.log (M + 2) ^ 2 := by
  classical
  obtain ⟨C, hC, h⟩ := dyadic_count_bound hRH hε
  set β : ℝ := 1 / 2 + 2 * ε with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  set q : ℝ := (2 : ℝ) ^ β with hq
  have hq1 : 1 < q := Real.one_lt_rpow one_lt_two hβ0
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq10 : 0 < q - 1 := by linarith
  refine ⟨C * q / (q - 1), div_pos (by positivity) hq10, fun M hM => ?_⟩
  set P : ℕ → Prop := fun n => (n : ℝ) ^ ((-1 : ℝ) / 2 - ε) < |coeff n| with hP
  set g : ℕ → ℝ := fun n => if P n then 1 else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by rw [hg]; simp only; split_ifs <;> norm_num
  have hcard : ∀ F : Finset ℕ, ((F.filter P).card : ℝ) = ∑ n ∈ F, g n := fun F => by
    rw [hg, Finset.sum_boole]
  have h1 : (count (largeAbs ε) M : ℝ) = ∑ n ∈ Finset.Icc 1 M, g n := by
    rw [← hcard, count]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [largeAbs, mem_inter_iff, mem_ofPred_eq, mem_Icc, Finset.coe_filter,
      Finset.mem_Icc, hP]
    tauto
  set k : ℕ := Nat.log 2 M + 1 with hk
  have hMk : M < 2 ^ k := Nat.lt_pow_succ_log_self one_lt_two M
  have hkM : 2 ^ k ≤ 2 * M := by
    rw [hk, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : ∑ n ∈ Finset.Icc 1 M, g n ≤ ∑ n ∈ Finset.Ico 1 (2 ^ k * 1), g n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => hg0 _
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_Ico]
    omega
  set ℓ : ℝ := Real.log (M + 2) with hℓ
  have h3 : ∀ j ∈ Finset.range k,
      ∑ n ∈ Finset.Ico (2 ^ j * 1) (2 ^ (j + 1) * 1), g n ≤ C * ℓ ^ 2 * q ^ j := by
    intro j hj
    rw [mul_one, mul_one]
    have h4 : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g n ≤
        ∑ n ∈ Finset.Icc (2 ^ j) (2 * 2 ^ j), g n := by
      rw [pow_succ']
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ => hg0 _
    rw [← hcard (Finset.Icc (2 ^ j) (2 * 2 ^ j))] at h4
    refine h4.trans ((h _ Nat.one_le_two_pow).trans ?_)
    have h5 : (((2 ^ j : ℕ)) : ℝ) ^ β = q ^ j := by
      rw [hq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ β), ← Real.rpow_mul two_pos.le, mul_comm]
    have h6 : Real.log ((((2 ^ j : ℕ)) : ℝ) + 2) ≤ ℓ := by
      refine Real.log_le_log (by positivity) (add_le_add ?_ le_rfl)
      have h7 : 2 ^ j ≤ M := by
        refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
          (Nat.pow_log_le_self 2 (show M ≠ 0 by omega))
        rw [Finset.mem_range] at hj
        omega
      exact_mod_cast h7
    have h8 : 0 ≤ Real.log ((((2 ^ j : ℕ)) : ℝ) + 2) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ (((2 ^ j : ℕ)) : ℝ) := Nat.cast_nonneg _
      linarith)
    rw [h5, mul_right_comm C (ℓ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h8 h6 2) (by positivity)
  rw [sum_Ico_dyadic] at h2
  have h9 := h2.trans (Finset.sum_le_sum h3)
  rw [← Finset.mul_sum, geom_sum_eq hq1.ne'] at h9
  have h10 : q ^ k ≤ q * (M : ℝ) ^ β := by
    have h11 : q ^ k = ((2 : ℝ) ^ k) ^ β := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast 2 k,
        ← Real.rpow_mul two_pos.le, mul_comm]
    rw [h11, hq, ← Real.mul_rpow two_pos.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkM) hβ0.le
  have h12 : (q ^ k - 1) / (q - 1) ≤ q * (M : ℝ) ^ β / (q - 1) :=
    div_le_div_of_nonneg_right (by linarith) hq10.le
  rw [h1]
  refine h9.trans ((mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq ?_)
  ring

lemma count_mono {S T : Set ℕ} (h : S ⊆ T) (M : ℕ) : count S M ≤ count T M :=
  Set.ncard_le_ncard (inter_subset_inter_left _ h) ((finite_Icc 1 M).inter_of_right _)

lemma HasDensityZero.mono {S T : Set ℕ} (h : S ⊆ T) (hT : HasDensityZero T) :
    HasDensityZero S := by
  refine squeeze_zero (fun M => by positivity) (fun M => ?_) hT
  exact div_le_div_of_nonneg_right (by exact_mod_cast count_mono h M) (Nat.cast_nonneg _)

/-- Under RH, for `ε < 1/4`, the set `|c_n| > n^{-1/2-ε}` has density zero. -/
theorem density_zero (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    HasDensityZero (largeAbs ε) := by
  obtain ⟨C, hC, h⟩ := count_bound hRH hε
  set β : ℝ := 1 / 2 + 2 * ε with hβ
  have hβ1 : β < 1 := by rw [hβ]; linarith
  set e : ℝ := (1 - β) / 4 with he
  have he0 : 0 < e := by rw [he]; linarith
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ e := by
    filter_upwards [(isLittleO_log_rpow_atTop he0).bound one_pos, eventually_ge_atTop 1]
      with x hx h1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (by positivity)] at hx
    exact hx
  have h2 : ∀ᶠ M : ℕ in atTop, Real.log (M + 2) ≤ ((M : ℝ) + 2) ^ e :=
    ((tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).eventually h1)
  have h3 : Tendsto (fun M : ℕ => C * (3 : ℝ) ^ (2 * e) * (M : ℝ) ^ (-(2 * e))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show 0 < 2 * e by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul (C * (3 : ℝ) ^ (2 * e))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_ h3
  filter_upwards [h2, eventually_ge_atTop 1] with M hM hM1
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (0 : ℝ) < M := by linarith
  have h4 : Real.log (M + 2) ^ 2 ≤ (3 : ℝ) ^ (2 * e) * (M : ℝ) ^ (2 * e) := by
    have h5 : Real.log (M + 2) ≤ (3 * (M : ℝ)) ^ e :=
      hM.trans (Real.rpow_le_rpow (by positivity) (by linarith) he0.le)
    have h6 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h5 2
    rw [← Real.rpow_natCast ((3 * (M : ℝ)) ^ e), ← Real.rpow_mul (by positivity),
      Nat.cast_ofNat, mul_comm e, Real.mul_rpow (by norm_num) hM0.le] at h6
    exact h6
  rw [div_le_iff₀ hM0]
  refine (h M hM1).trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_)
  have h7 : (M : ℝ) ^ β * (M : ℝ) ^ (2 * e) = (M : ℝ) ^ (-(2 * e)) * M := by
    nth_rewrite 4 [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
    congr 1
    rw [he]; ring
  linear_combination C * (3 : ℝ) ^ (2 * e) * h7

/-- A set whose counting function is eventually at least `δ M` does not have density zero, so
`¬ HasDensityZero` is weaker than "a positive proportion". -/
lemma not_hasDensityZero_of_proportion {S : Set ℕ}
    (h : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ M : ℕ, N ≤ M → δ * M ≤ (count S M : ℝ)) :
    ¬ HasDensityZero S := by
  obtain ⟨δ, hδ, N, h⟩ := h
  intro h0
  obtain ⟨M, h1, h2⟩ := ((h0.eventually (gt_mem_nhds hδ)).and
    (eventually_ge_atTop (max N 1))).exists
  have hM : (0 : ℝ) < M := by exact_mod_cast le_trans (le_max_right N 1) h2
  rw [div_lt_iff₀ hM] at h1
  linarith [h M (le_trans (le_max_left _ _) h2)]

/-- Smith's upper bound for one `ε`: `c_n = O(n^{-1/2+ε})`. -/
def UpperBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |coeff n| ≤ C * (n : ℝ) ^ ((-1 : ℝ) / 2 + ε)

/-- The upper bound for a single `ε ≤ 1/2` already implies the Riemann hypothesis. -/
theorem riemannHypothesis_of_upperBound {ε : ℝ} (hε : ε ≤ 1 / 2) (h : UpperBound ε) :
    RiemannHypothesis := by
  obtain ⟨C, N, h⟩ := h
  refine riemannHypothesis_of_coeff_bound 0 (max C 0) (max N 1) fun n hn => ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 1) hn
  rw [pow_zero, mul_one]
  refine (h n (le_trans (le_max_left _ _) hn)).trans ?_
  have h2 : (n : ℝ) ^ ((-1 : ℝ) / 2 + ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
    (mul_le_of_le_one_right (le_max_right _ _) h2)

/-- For every `0 < ε < 1/4` the three clauses of Smith's conjecture cannot hold together, even
with "positive fraction" read as just "not of density zero". -/
theorem not_coffey_smith_at {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    ¬ (UpperBound ε ∧ ¬ HasDensityZero (positiveLarge ε) ∧
      ¬ HasDensityZero (negativeLarge ε)) := by
  rintro ⟨hU, hpos, -⟩
  have hRH := riemannHypothesis_of_upperBound (by linarith) hU
  exact hpos ((density_zero hRH hε hε4).mono (positiveLarge_subset ε))

/-- **The Coffey–Smith conjecture is false.** -/
theorem coffey_smith_conjecture_false :
    ¬ ∀ ε : ℝ, 0 < ε → UpperBound ε ∧ ¬ HasDensityZero (positiveLarge ε) ∧
      ¬ HasDensityZero (negativeLarge ε) := fun h =>
  not_coffey_smith_at (ε := 1 / 8) (by norm_num) (by norm_num) (h _ (by norm_num))

end CoffeySmith

namespace CoffeySmith

open Real in
theorem coeff_zero : coeff 0 = 0 := by simp [coeff, germ]

/-- A value check on the definitions: `c₁` is the Euler–Mascheroni constant. -/
theorem coeff_one : coeff 1 = Real.eulerMascheroniConstant := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hz : zetaE =ᶠ[𝓝 (1 : ℂ)] riemannZeta₁ := by
    have h3 : {w : ℂ | 1 / 16 < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [h3] with w hw
    rcases eq_or_ne w 1 with rfl | h1
    · rw [zetaE_one, riemannZeta₁_one]
    · rw [zetaE_eq_mul_zeta hw h1, riemannZeta_eq_inv_sub_mul h1,
        mul_inv_cancel_left₀ (sub_ne_zero.2 h1)]
  have h1 : deriv diskZeta 0 = (Real.eulerMascheroniConstant : ℂ) := by
    rw [(hasDerivAt_diskZeta h0).deriv, sub_zero, inv_one, one_pow, mul_one, hz.deriv_eq,
      deriv_riemannZeta₁_one]
  have h2 : deriv germ 0 = (Real.eulerMascheroniConstant : ℂ) := by
    rw [germ_eventuallyEq.deriv_eq]
    have h3 := ((hasDerivAt_diskZeta h0).clog
      (by rw [diskZeta_zero]; exact one_mem_slitPlane)).deriv
    rw [h3, diskZeta_zero, div_one, ← (hasDerivAt_diskZeta h0).deriv, h1]
  simp [coeff, iteratedDeriv_one, h2]

/-- Section 5: under RH each signed set, and their union, has density zero. -/
theorem density_zero_signed (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    HasDensityZero (positiveLarge ε) ∧ HasDensityZero (negativeLarge ε) ∧
      HasDensityZero (positiveLarge ε ∪ negativeLarge ε) :=
  ⟨(density_zero hRH hε hε4).mono (positiveLarge_subset ε),
    (density_zero hRH hε hε4).mono (negativeLarge_subset ε),
    (density_zero hRH hε hε4).mono
      (Set.union_subset (positiveLarge_subset ε) (negativeLarge_subset ε))⟩

/-- Section 6 with a real exponent. -/
theorem riemannHypothesis_of_coeff_bound_rpow (A C : ℝ) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → |coeff n| ≤ C * (n : ℝ) ^ A) : RiemannHypothesis := by
  refine riemannHypothesis_of_coeff_bound ⌈A⌉₊ (max C 0) (max N 1) fun n hn => ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 1) hn
  refine (h n (le_trans (le_max_left _ _) hn)).trans ?_
  refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)

/-- The headline with "positive fraction" read as a positive lower proportion (the form of the
Prove2Me statement). -/
theorem coffey_smith_false_proportion :
    ¬ ∀ ε : ℝ, 0 < ε → UpperBound ε ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ M : ℕ, N ≤ M → δ * M ≤ (count (positiveLarge ε) M : ℝ)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ M : ℕ, N ≤ M → δ * M ≤ (count (negativeLarge ε) M : ℝ)) :=
  fun h => coffey_smith_conjecture_false fun ε hε =>
    ⟨(h ε hε).1, not_hasDensityZero_of_proportion (h ε hε).2.1,
      not_hasDensityZero_of_proportion (h ε hε).2.2⟩

end CoffeySmith
