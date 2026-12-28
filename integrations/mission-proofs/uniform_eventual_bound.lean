-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLebesgueLengths.Proof_uniform_eventual_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLebesgueLengths

open Prove2MeLebesgueLengths

namespace Prove2MeLebesgueLengths.Proof_uniform_eventual_bound

noncomputable def Uf (w : ℂ) : ℝ := Real.sqrt ((‖1 - w^2‖ + (1-w^2).re)/2)

lemma Uf_eq (w h : ℂ) (hh : h^2 = 1 - w^2) : Uf w = |h.re| := by
  unfold Uf
  rw [← Real.sqrt_sq_eq_abs, ← hh]
  congr 1
  have : ‖h^2‖ = h.re^2 + h.im^2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [this, sq h]; simp [Complex.mul_re]; ring

lemma Uf_cont : Continuous Uf := by unfold Uf; fun_prop

lemma Uf_nonneg (w : ℂ) : 0 ≤ Uf w := Real.sqrt_nonneg _

lemma nsq (w : ℂ) : ‖w‖^2 = w.re^2 + w.im^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma Uf_le (w : ℂ) : Uf w ≤ 1 + |w.im| := by
  unfold Uf
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h1 : ‖1 - w^2‖ ≤ 1 + ‖w‖^2 := by
    refine (norm_sub_le _ _).trans ?_
    simp
  have h2 : (1 - w^2).re = 1 - w.re^2 + w.im^2 := by simp [sq, Complex.mul_re]; ring
  rw [nsq] at h1
  rw [h2]
  nlinarith [abs_nonneg w.im, sq_abs w.im]

lemma Uf_ge (w : ℂ) : 1 - ‖w‖^2 ≤ Uf w := by
  by_cases h : 1 - ‖w‖^2 ≤ 0
  · exact h.trans (Uf_nonneg w)
  push Not at h
  unfold Uf
  apply Real.le_sqrt_of_sq_le
  have h2 : (1 - w^2).re = 1 - w.re^2 + w.im^2 := by simp [sq, Complex.mul_re]; ring
  have h3 := Complex.re_le_norm (1 - w^2)
  have h4 := nsq w
  nlinarith [sq_nonneg w.im, sq_nonneg ‖w‖]

lemma Uf_real (x : ℝ) (hx : 1 ≤ |x|) : Uf (x:ℂ) = 0 := by
  unfold Uf
  have h1 : (1 - (x:ℂ)^2) = ((1 - x^2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : 1 ≤ x^2 := by
    have := sq_abs x
    nlinarith
  rw [h1, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  simp

lemma exists_ch : ∃ c : ℂ → ℂ, Differentiable ℂ c ∧ ∀ h, c (h^2) = Complex.cosh h := by
  refine ⟨fun t => ∑' n : ℕ, t^n / ((2*n).factorial : ℂ), ?_, ?_⟩
  · intro t
    have h1 : DifferentiableOn ℂ (fun t : ℂ => ∑' n : ℕ, t^n / ((2*n).factorial : ℂ))
        (Metric.ball 0 (‖t‖+1)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun n => (‖t‖+1)^n / (n.factorial:ℝ)) (Real.summable_pow_div_factorial _)
        (fun i => by fun_prop) Metric.isOpen_ball ?_
      intro i w hw
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have : ‖w‖ ≤ ‖t‖+1 := by simpa using (mem_ball_zero_iff.1 hw).le
      gcongr
      omega
    exact h1.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))
  · intro h
    have := (Complex.hasSum_cosh h).tsum_eq
    simpa [pow_mul] using this

lemma jensen (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 r))
    (h0 : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) 0 r := by
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall 0 |r|) := by rwa [abs_of_pos hr]
  rw [AnalyticOnNhd.circleAverage_log_norm hr.ne' hf' h0]
  have : 0 ≤ ∑ᶠ (u : ℂ), ((MeromorphicOn.divisor f (Metric.closedBall 0 |r|)) u : ℝ) *
      Real.log (r * ‖(0:ℂ) - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hu : u ∈ Metric.closedBall (0:ℂ) |r|
    · apply mul_nonneg
      · have := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf'
        exact_mod_cast this u
      · by_cases hu0 : u = 0
        · simp [hu0]
        · apply Real.log_nonneg
          rw [← div_eq_mul_inv, one_le_div (by simpa using hu0)]
          simpa [abs_of_pos hr] using hu
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
  linarith

lemma norm_cosh_le (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp |z.re| := by
  rw [Complex.cosh, norm_div]
  have h1 := norm_add_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp, Complex.norm_exp] at h1
  have h2 : Real.exp z.re ≤ Real.exp |z.re| := Real.exp_le_exp.2 (le_abs_self _)
  have h3 : Real.exp (-z).re ≤ Real.exp |z.re| := Real.exp_le_exp.2 (by simpa using neg_abs_le z.re |> fun h => by linarith [neg_le_abs z.re])
  simp only [Complex.norm_ofNat]
  linarith

lemma norm_cosh_ge (z : ℂ) (hz : 1 ≤ |z.re|) : Real.exp |z.re| / 4 ≤ ‖Complex.cosh z‖ := by
  have key : ∀ z : ℂ, 1 ≤ z.re → Real.exp z.re / 4 ≤ ‖Complex.cosh z‖ := by
    intro z hz
    rw [Complex.cosh, norm_div]
    have h1 := norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
    rw [norm_neg, Complex.norm_exp, Complex.norm_exp, sub_neg_eq_add] at h1
    simp only [Complex.norm_ofNat]
    have h2 : Real.exp (-z).re ≤ 1 := Real.exp_le_one_iff.2 (by simp; linarith)
    have h3 := Real.add_one_le_exp z.re
    linarith
  rcases le_total 0 z.re with h | h
  · rw [abs_of_nonneg h] at hz ⊢; exact key z hz
  · rw [abs_of_nonpos h] at hz ⊢
    have := key (-z) (by simpa using hz)
    simpa using this

lemma submean (F : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 r)) :
    Uf (F 0) ≤ Real.circleAverage (fun z => Uf (F z)) 0 r := by
  obtain ⟨c, hc, hch⟩ := exists_ch
  have hint : CircleIntegrable (fun z => Uf (F z)) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact Uf_cont.comp_continuousOn (hF.continuousOn.mono Metric.sphere_subset_closedBall)
  rcases (Uf_nonneg (F 0)).eq_or_lt with h0 | h0
  · rw [← h0, Real.circleAverage_def]
    apply smul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by positivity) (fun _ _ => Uf_nonneg _)
  by_contra hcon
  push Not at hcon
  set ρ := Uf (F 0) with hρ
  set A := Real.circleAverage (fun z => Uf (F z)) 0 r with hA
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1/ρ) (Real.log 4 / (ρ - A)))
  have hN1 : 1 ≤ N * ρ := by
    have := (le_max_left _ _).trans_lt hN
    rw [div_lt_iff₀ h0] at this; exact this.le
  have hN2 : Real.log 4 < N * (ρ - A) := by
    have := (le_max_right _ _).trans_lt hN
    rwa [div_lt_iff₀ (by linarith)] at this
  set f : ℂ → ℂ := fun z => c ((N:ℂ)^2 * (1 - F z^2)) with hf
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall 0 r) := by
    intro z hz
    have h1 : AnalyticAt ℂ c ((N:ℂ)^2 * (1 - F z^2)) := hc.analyticAt _
    have h2 : AnalyticAt ℂ (fun z => (N:ℂ)^2 * (1 - F z^2)) z := by
      have := hF z hz
      fun_prop
    exact AnalyticAt.comp' (g := c) h1 h2
  have hrep : ∀ z, ∃ h : ℂ, |h.re| = N * Uf (F z) ∧ f z = Complex.cosh h := by
    intro z
    obtain ⟨h, hh⟩ := IsSepClosed.exists_pow_nat_eq (1 - F z ^ 2) 2
    refine ⟨N * h, ?_, ?_⟩
    · rw [Uf_eq (F z) h hh]
      simp [abs_mul]
    · rw [hf]; simp only; rw [← hch, mul_pow, hh]
  have hup : ∀ z, Real.log ‖f z‖ ≤ N * Uf (F z) := by
    intro z
    obtain ⟨h, h1, h2⟩ := hrep z
    rw [h2, ← h1]
    by_cases h3 : Complex.cosh h = 0
    · simp [h3]
    · rw [Real.log_le_iff_le_exp (by simpa using h3)]
      exact norm_cosh_le h
  have hlow : Real.exp (N * ρ) / 4 ≤ ‖f 0‖ := by
    obtain ⟨h, h1, h2⟩ := hrep 0
    rw [h2, ← h1]
    exact norm_cosh_ge h (by rw [h1]; exact hN1)
  have hf0 : 0 < ‖f 0‖ := lt_of_lt_of_le (by positivity) hlow
  have h1 := jensen f r hr hfa (by simpa using hf0)
  have h2 : N * ρ - Real.log 4 ≤ Real.log ‖f 0‖ := by
    rw [Real.le_log_iff_exp_le hf0, Real.exp_sub, Real.exp_log (by norm_num)]
    exact hlow
  have h3 : Real.circleAverage (fun z => Real.log ‖f z‖) 0 r ≤
      Real.circleAverage (fun z => (N:ℝ) * Uf (F z)) 0 r := by
    apply Real.circleAverage_mono
    · apply MeromorphicOn.circleIntegrable_log_norm
      rw [abs_of_pos hr]
      exact fun z hz => (hfa z (Metric.sphere_subset_closedBall hz)).meromorphicAt
    · exact hint.const_smul (a := (N:ℝ))
    · intro x _; exact hup x
  have h4 : Real.circleAverage (fun z => (N:ℝ) * Uf (F z)) 0 r = N * A := by
    rw [hA, Real.circleAverage_def, Real.circleAverage_def]
    simp only [smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  rw [h4] at h3
  linarith

noncomputable def Gf {n : ℕ} (x a : Fin n → ℝ) (z : ℂ) : ℂ := ∑ i, (a i : ℂ) / (z - x i)

noncomputable def Cay (h : ℝ) (ζ : ℂ) : ℂ := Complex.I * h * ((1 + ζ) / (1 - ζ))

lemma cay_im (h : ℝ) (hh : 0 < h) (ζ : ℂ) (hζ : ‖ζ‖ < 1) : 0 < (Cay h ζ).im := by
  have h1 : (Cay h ζ).im = h * ((1 + ζ) / (1 - ζ)).re := by
    unfold Cay; simp [Complex.mul_im]
  have h2 : ζ.re^2 + ζ.im^2 < 1 := by
    rw [← nsq]; nlinarith [norm_nonneg ζ]
  have h3 : 0 < Complex.normSq (1 - ζ) := by
    rw [Complex.normSq_pos]
    intro h4
    have : ζ = 1 := (sub_eq_zero.1 h4).symm
    rw [this] at hζ; simp at hζ
  rw [h1, Complex.div_re, ← add_div]
  apply mul_pos hh
  apply div_pos _ h3
  simp
  nlinarith

lemma term_im (a x : ℝ) (z : ℂ) : ((a:ℂ) / (z - x)).im = - a * (z.im / Complex.normSq (z - x)) := by
  rw [Complex.div_im]; simp; ring

lemma im_G_le {n : ℕ} (x a : Fin n → ℝ) (z : ℂ) (hz : 0 < z.im) :
    |(Gf x a z).im| ≤ - (Gf x (fun i => |a i|) z).im := by
  unfold Gf
  rw [Complex.im_sum, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [term_im, term_im, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hz.le (Complex.normSq_nonneg _))]
  ring

lemma G_an {n : ℕ} (x a : Fin n → ℝ) (z : ℂ) (hz : ∀ i, z ≠ x i) : AnalyticAt ℂ (Gf x a) z := by
  unfold Gf
  apply Finset.analyticAt_fun_sum
  intro i _
  have : z - x i ≠ 0 := sub_ne_zero.2 (hz i)
  fun_prop (disch := exact this)

lemma cay_an (h : ℝ) (z : ℂ) (hz : z ≠ 1) : AnalyticAt ℂ (Cay h) z := by
  unfold Cay
  have : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  fun_prop (disch := exact this)

noncomputable def sfun {n : ℕ} (x a : Fin n → ℝ) (b h : ℝ) (ζ : ℂ) : ℝ :=
  1 - (Gf x (fun i => |a i|) (Cay h ζ)).im / b - Uf (Gf x a (Cay h ζ) / b)

lemma ne_real (z : ℂ) (hz : 0 < z.im) (x : ℝ) : z ≠ x := by
  rintro rfl; simp at hz

lemma sfun_nonneg {n : ℕ} (x a : Fin n → ℝ) (b h : ℝ) (hb : 0 < b) (hh : 0 < h) (ζ : ℂ)
    (hζ : ‖ζ‖ < 1) : 0 ≤ sfun x a b h ζ := by
  unfold sfun
  have h1 := im_G_le x a _ (cay_im h hh ζ hζ)
  have h2 := Uf_le (Gf x a (Cay h ζ) / b)
  rw [Complex.div_ofReal_im, abs_div, abs_of_pos hb] at h2
  have h3 := div_le_div_of_nonneg_right h1 hb.le
  rw [neg_div] at h3
  linarith

lemma sfun_cont {n : ℕ} (x a : Fin n → ℝ) (b h : ℝ) (ζ : ℂ)
    (hζ : ζ ≠ 1) (hz : ∀ i, Cay h ζ ≠ x i) : ContinuousAt (sfun x a b h) ζ := by
  have h1 := (cay_an h ζ hζ).continuousAt
  have h2 : ContinuousAt (fun ζ => Gf x a (Cay h ζ)) ζ :=
    ContinuousAt.comp' (g := Gf x a) (G_an x a _ hz).continuousAt h1
  have h3 : ContinuousAt (fun ζ => Gf x (fun i => |a i|) (Cay h ζ)) ζ :=
    ContinuousAt.comp' (g := Gf x (fun i => |a i|)) (G_an x _ _ hz).continuousAt h1
  unfold sfun
  have h4 : ContinuousAt (fun ζ => Uf (Gf x a (Cay h ζ) / b)) ζ :=
    Uf_cont.continuousAt.comp' (h2.div_const _)
  have h5 : ContinuousAt (fun ζ => (Gf x (fun i => |a i|) (Cay h ζ)).im) ζ :=
    Complex.continuous_im.continuousAt.comp' h3
  exact (continuousAt_const.sub (h5.div_const _)).sub h4

lemma ne_one_of (ζ : ℂ) (hζ : ‖ζ‖ < 1) : ζ ≠ 1 := by rintro rfl; simp at hζ

lemma sfun_avg {n : ℕ} (x a : Fin n → ℝ) (b h : ℝ) (hb : 0 < b) (hh : 0 < h) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) : Real.circleAverage (sfun x a b h) 0 r ≤ sfun x a b h 0 := by
  have hball : ∀ z ∈ Metric.closedBall (0:ℂ) r, ‖z‖ < 1 := fun z hz =>
    (mem_closedBall_zero_iff.1 hz).trans_lt hr1
  have hcomp : ∀ a : Fin n → ℝ, AnalyticOnNhd ℂ (fun ζ => Gf x a (Cay h ζ)) (Metric.closedBall 0 r) := by
    intro a z hz
    have h1 := cay_an h z (ne_one_of z (hball z hz))
    have h2 := G_an x a (Cay h z) (fun i => ne_real _ (cay_im h hh z (hball z hz)) _)
    exact AnalyticAt.comp' (g := Gf x a) h2 h1
  have hF : AnalyticOnNhd ℂ (fun ζ => Gf x a (Cay h ζ) / b) (Metric.closedBall 0 r) := by
    intro z hz
    have := hcomp a z hz
    exact this.div_const
  have h1 := submean _ r hr hF
  have h2 : Real.circleAverage (fun ζ => (Gf x (fun i => |a i|) (Cay h ζ)).im) 0 r
      = (Gf x (fun i => |a i|) (Cay h 0)).im := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
      (f := fun ζ => (Gf x (fun i => |a i|) (Cay h ζ)).im)
    rw [abs_of_pos hr]
    intro z hz
    exact (hcomp _ z hz).harmonicAt_im
  have hss := Metric.sphere_subset_closedBall (x := (0:ℂ)) (ε := r)
  have i1 : CircleIntegrable (fun ζ => (Gf x (fun i => |a i|) (Cay h ζ)).im) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact Complex.continuous_im.comp_continuousOn ((hcomp _).continuousOn.mono hss)
  have i2 : CircleIntegrable (fun ζ => Uf (Gf x a (Cay h ζ) / b)) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact Uf_cont.comp_continuousOn (hF.continuousOn.mono hss)
  have h3 : Real.circleAverage (sfun x a b h) 0 r = 1 -
      Real.circleAverage (fun ζ => (Gf x (fun i => |a i|) (Cay h ζ)).im) 0 r / b -
      Real.circleAverage (fun z => Uf (Gf x a (Cay h z) / b)) 0 r := by
    simp only [Real.circleAverage_def, smul_eq_mul]
    unfold sfun
    unfold CircleIntegrable at i1 i2
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_div,
      intervalIntegral.integral_const]
    · have := Real.pi_pos
      simp only [smul_eq_mul]
      field_simp
      ring
    · exact intervalIntegrable_const
    · exact i1.div_const _
    · exact intervalIntegrable_const.sub (i1.div_const _)
    · exact i2
  rw [h3, h2]
  unfold sfun
  linarith

lemma circle_g (t : ℝ) : circleMap 0 1 (Real.pi + 2 * Real.arctan t) =
    -((1 + Complex.I * t) / (1 - Complex.I * t)) := by
  have hpos : (0:ℝ) < 1 + t^2 := by positivity
  have hs : (Real.sqrt (1+t^2))^2 = 1 + t^2 := Real.sq_sqrt hpos.le
  have hs0 : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hne : (1 - Complex.I * t) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h1 : Complex.exp (Real.arctan t * Complex.I) ^ 2 = (1 + Complex.I * t) / (1 - Complex.I * t) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    rw [eq_div_iff hne]
    have hs' : ((Real.sqrt (1+t^2) : ℝ) : ℂ)^2 = 1 + t^2 := by exact_mod_cast hs
    have hs0' : ((Real.sqrt (1+t^2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0
    push_cast
    field_simp
    rw [hs']
    ring_nf
    simp only [Complex.I_sq, show Complex.I^3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  rw [circleMap, ← h1, ← Complex.exp_nat_mul]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, Nat.cast_ofNat]
  rw [show ((Real.pi:ℂ) + 2 * (Real.arctan t:ℂ)) * Complex.I = Real.pi * Complex.I + 2 * (Real.arctan t * Complex.I) by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  simp

lemma cay_g (h : ℝ) (hh : 0 < h) (y : ℝ) :
    Cay h (circleMap 0 1 (Real.pi + 2 * Real.arctan (y / h))) = y ∧
    circleMap 0 1 (Real.pi + 2 * Real.arctan (y / h)) ≠ 1 := by
  rw [circle_g]
  have hne : (1 - Complex.I * ((y/h : ℝ):ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e1 : (1 - -((1 + Complex.I * ((y/h : ℝ):ℂ)) / (1 - Complex.I * ((y/h : ℝ):ℂ)))) =
      2 / (1 - Complex.I * ((y/h : ℝ):ℂ)) := by
    field_simp; ring
  have e2 : (1 + -((1 + Complex.I * ((y/h : ℝ):ℂ)) / (1 - Complex.I * ((y/h : ℝ):ℂ)))) =
      (-2 * Complex.I * ((y/h : ℝ):ℂ)) / (1 - Complex.I * ((y/h : ℝ):ℂ)) := by
    field_simp; ring
  constructor
  · unfold Cay
    rw [e1, e2, div_div_div_cancel_right₀ hne]
    push_cast
    field_simp
    simp [Complex.I_sq]
  · intro h1
    have h2 := e1
    rw [h1, sub_self] at h2
    exact (div_ne_zero two_ne_zero hne) h2.symm

def Eset {n : ℕ} (x a : Fin n → ℝ) (b : ℝ) : Set ℝ :=
  {y | y ∈ Set.Icc (-1:ℝ) 1 ∧ (∀ i, y ≠ x i) ∧ b ≤ |∑ i, a i / (y - x i)|}

lemma Eset_meas {n : ℕ} (x a : Fin n → ℝ) (b : ℝ) : MeasurableSet (Eset x a b) := by
  have h1 : MeasurableSet {y : ℝ | ∀ i, y ≠ x i} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_singleton (x i)).compl
  have h2 : MeasurableSet {y : ℝ | b ≤ |∑ i, a i / (y - x i)|} := by
    apply measurableSet_le measurable_const
    apply Measurable.abs
    exact Finset.measurable_fun_sum _ fun i _ => (measurable_id.sub_const _).const_div _
  exact measurableSet_Icc.inter (h1.inter h2)

lemma sfun_one {n : ℕ} (x a : Fin n → ℝ) (b h : ℝ) (hb : 0 < b) (hh : 0 < h) (y : ℝ)
    (hy : y ∈ Eset x a b) :
    sfun x a b h (circleMap 0 1 (Real.pi + 2 * Real.arctan (y / h))) = 1 := by
  unfold sfun
  rw [(cay_g h hh y).1]
  have h1 : ∀ a : Fin n → ℝ, Gf x a (y:ℂ) = ((∑ i, a i / (y - x i) : ℝ) : ℂ) := by
    intro a; unfold Gf; push_cast; rfl
  rw [h1, h1, Complex.ofReal_im, ← Complex.ofReal_div, Uf_real]
  · simp
  · rw [abs_div, abs_of_pos hb, one_le_div hb]; exact hy.2.2

lemma sfun_zero {n : ℕ} (x a : Fin n → ℝ) (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    sfun x a b h 0 ≤ (∑ i, |a i|) / (h * b) + (∑ i, |a i|)^2 / (h * b)^2 := by
  have hC : Cay h 0 = Complex.I * h := by unfold Cay; simp
  have hn : ∀ i, h^2 ≤ Complex.normSq (Complex.I * h - x i) := by
    intro i; rw [Complex.normSq_apply]; simp; nlinarith [mul_self_nonneg (x i)]
  have h1 : - (Gf x (fun i => |a i|) (Complex.I * h)).im ≤ (∑ i, |a i|) / h := by
    unfold Gf
    rw [Complex.im_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [term_im]
    have h2 : (Complex.I * (h:ℂ)).im = h := by simp
    rw [h2]
    have h3 : h / Complex.normSq (Complex.I * h - x i) ≤ 1 / h := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) (hn i)) hh]
      nlinarith [hn i]
    calc -(-|a i| * (h / Complex.normSq (Complex.I * h - x i))) = |a i| * (h / Complex.normSq (Complex.I * h - x i)) := by ring
      _ ≤ |a i| * (1 / h) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = |a i| / h := by ring
  have h2 : ‖Gf x a (Complex.I * h)‖ ≤ (∑ i, |a i|) / h := by
    unfold Gf
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    apply div_le_div_of_nonneg_left (abs_nonneg _) hh
    have := hn i
    rw [Complex.normSq_eq_norm_sq] at this
    exact le_of_sq_le_sq this (norm_nonneg _) |> fun h => h
  have h3 := Uf_ge (Gf x a (Complex.I * h) / b)
  unfold sfun
  rw [hC]
  have h4 : ‖Gf x a (Complex.I * h) / b‖ ≤ (∑ i, |a i|) / (h * b) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, ← div_div]
    exact div_le_div_of_nonneg_right h2 hb.le
  have h5 : ‖Gf x a (Complex.I * h) / b‖^2 ≤ (∑ i, |a i|)^2 / (h * b)^2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  have h6 := div_le_div_of_nonneg_right h1 hb.le
  rw [neg_div, div_div] at h6
  linarith

lemma boole_h {n : ℕ} (x a : Fin n → ℝ) (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    ENNReal.ofReal (2 * h / (h^2+1)) * MeasureTheory.volume (Eset x a b) ≤
      ENNReal.ofReal (2 * Real.pi * sfun x a b h 0) := by
  have hpi := Real.pi_pos
  set r : ℕ → ℝ := fun n => 1 - 1 / ((n:ℝ) + 2) with hr
  have hr0 : ∀ n, 0 < r n := by
    intro n
    have : 1 / ((n:ℝ)+2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [hr]; linarith
  have hr1 : ∀ n, r n < 1 := by
    intro n
    have : 0 < 1 / ((n:ℝ)+2) := by positivity
    simp only [hr]; linarith
  have hrt : Filter.Tendsto r Filter.atTop (nhds 1) := by
    have : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.div_atTop tendsto_const_nhds
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h := this.const_sub 1
    rw [sub_zero] at h
    exact h
  have hnorm : ∀ n θ, ‖circleMap 0 (r n) θ‖ < 1 := by
    intro n θ
    rw [norm_circleMap_zero, abs_of_pos (hr0 n)]; exact hr1 n
  have hcont : ∀ n, Continuous (fun θ => sfun x a b h (circleMap 0 (r n) θ)) := by
    intro n
    rw [continuous_iff_continuousAt]
    intro θ
    have h1 := sfun_cont x a b h (circleMap 0 (r n) θ) (ne_one_of _ (hnorm n θ))
      (fun i => ne_real _ (cay_im h hh _ (hnorm n θ)) _)
    exact ContinuousAt.comp' (g := sfun x a b h) h1 (continuous_circleMap 0 (r n)).continuousAt
  set f : ℕ → ℝ → ENNReal := fun n θ => ENNReal.ofReal (sfun x a b h (circleMap 0 (r n) θ)) with hf
  have hfm : ∀ n, Measurable (f n) := fun n => (hcont n).measurable.ennreal_ofReal
  have hint : ∀ n, ∫⁻ θ in Set.Ioc 0 (2*Real.pi), f n θ ≤ ENNReal.ofReal (2 * Real.pi * sfun x a b h 0) := by
    intro n
    rw [hf]
    simp only
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · apply ENNReal.ofReal_le_ofReal
      have h1 := sfun_avg x a b h hb hh (r n) (hr0 n) (hr1 n)
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity), smul_eq_mul,
        inv_mul_le_iff₀ (by positivity)] at h1
      exact h1
    · exact (hcont n).integrableOn_Ioc
    · exact Filter.Eventually.of_forall fun θ => sfun_nonneg x a b h hb hh _ (hnorm n θ)
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := MeasureTheory.volume.restrict (Set.Ioc 0 (2*Real.pi)))
    (u := Filter.atTop) hfm
  have hlim2 : Filter.liminf (fun n => ∫⁻ θ in Set.Ioc 0 (2*Real.pi), f n θ) Filter.atTop ≤
      ENNReal.ofReal (2 * Real.pi * sfun x a b h 0) := by
    refine (Filter.liminf_le_liminf (Filter.Eventually.of_forall hint)).trans ?_
    simp
  refine le_trans ?_ (hfatou.trans hlim2)
  set g : ℝ → ℝ := fun y => Real.pi + 2 * Real.arctan (y / h) with hg
  have hgsub : g '' (Eset x a b) ⊆ Set.Ioc 0 (2*Real.pi) := by
    rintro _ ⟨y, _, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan (y/h)
    have h2 := Real.arctan_lt_pi_div_two (y/h)
    simp only [hg]
    constructor <;> linarith
  have hginj : Set.InjOn g (Eset x a b) := by
    intro y _ z _ hyz
    simp only [hg] at hyz
    have h1 : Real.arctan (y/h) = Real.arctan (z/h) := by linarith
    have h2 := Real.arctan_injective h1
    field_simp at h2
    exact h2
  have hgd : ∀ y ∈ Eset x a b, HasDerivWithinAt g (2 * (1 / (1 + (y/h)^2) * (1/h))) (Eset x a b) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => y / h) (1/h) y := (hasDerivAt_id y).div_const h
    exact (((h1.arctan).const_mul 2).const_add Real.pi).hasDerivWithinAt
  have hgm : MeasurableSet (g '' (Eset x a b)) :=
    (Eset_meas x a b).image_of_continuousOn_injOn (by simp only [hg]; fun_prop) hginj
  have h1 : ∫⁻ θ in g '' (Eset x a b), (1:ENNReal) ≤
      ∫⁻ θ in Set.Ioc 0 (2*Real.pi), Filter.liminf (fun n => f n θ) Filter.atTop := by
    refine le_trans ?_ (MeasureTheory.lintegral_mono_set hgsub)
    apply MeasureTheory.setLIntegral_mono' hgm
    rintro _ ⟨y, hy, rfl⟩
    have h2 : Filter.Tendsto (fun n => f n (g y)) Filter.atTop (nhds 1) := by
      have h3 : Filter.Tendsto (fun n => circleMap 0 (r n) (g y)) Filter.atTop (nhds (circleMap 0 1 (g y))) := by
        unfold circleMap
        have : Filter.Tendsto (fun n => ((r n : ℝ):ℂ)) Filter.atTop (nhds ((1:ℝ):ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).comp hrt
        exact (this.mul_const _).const_add _
      have h4 := sfun_cont x a b h (circleMap 0 1 (g y)) (cay_g h hh y).2
        (fun i => by rw [(cay_g h hh y).1]; exact_mod_cast hy.2.1 i)
      have h5 := h4.tendsto.comp h3
      rw [sfun_one x a b h hb hh y hy] at h5
      have h6 := ENNReal.tendsto_ofReal h5
      simpa using h6
    rw [h2.liminf_eq]
  refine le_trans ?_ h1
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (Eset_meas x a b) hgd hginj]
  rw [← MeasureTheory.setLIntegral_const]
  apply MeasureTheory.setLIntegral_mono' (Eset_meas x a b)
  intro y hy
  rw [mul_one]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (le_abs_self _)
  have h2 : 2 * (1 / (1 + (y/h)^2) * (1/h)) = 2 * h / (h^2 + y^2) := by field_simp
  rw [h2]
  have h3 : y^2 ≤ 1 := by nlinarith [hy.1.1, hy.1.2]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma boole {n : ℕ} (x a : Fin n → ℝ) (b : ℝ) (hb : 0 < b) :
    (MeasureTheory.volume (Eset x a b)).toReal ≤ Real.pi / b * ∑ i, |a i| := by
  set S := ∑ i, |a i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfin : MeasureTheory.volume (Eset x a b) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := MeasureTheory.volume (Set.Icc (-1:ℝ) 1))
    · simp
    · exact MeasureTheory.measure_mono fun y hy => hy.1
  have key : ∀ h : ℝ, 0 < h → (MeasureTheory.volume (Eset x a b)).toReal ≤
      Real.pi * (1 + h⁻¹^2) * (S / b + S^2 / b^2 * h⁻¹) := by
    intro h hh
    have h1 := boole_h x a b h hb hh
    have h0 := sfun_zero x a b h hb hh
    have hs0 := sfun_nonneg x a b h hb hh 0 (by simp)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    have hpi := Real.pi_pos
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 : 2 * h / (h^2+1) * (MeasureTheory.volume (Eset x a b)).toReal ≤
        2 * Real.pi * (S / (h * b) + S^2 / (h * b)^2) := h2.trans (by gcongr)
    have h4 : (MeasureTheory.volume (Eset x a b)).toReal = (h^2+1) / (2*h) *
      (2 * h / (h^2+1) * (MeasureTheory.volume (Eset x a b)).toReal) := by field_simp
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hlim : Filter.Tendsto (fun h : ℝ => Real.pi * (1 + h⁻¹^2) * (S / b + S^2 / b^2 * h⁻¹)) Filter.atTop
      (nhds (Real.pi * (1 + 0^2) * (S / b + S^2 / b^2 * 0))) := by
    have h0 := tendsto_inv_atTop_zero (𝕜 := ℝ)
    exact (((h0.pow 2).const_add 1).const_mul _).mul ((h0.const_mul _).const_add _)
  have := ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun h hh => key h (by linarith)⟩)
  refine this.trans (le_of_eq ?_)
  ring

lemma duality {ι : Type} [Fintype ι] (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hf0 : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ f t) (ν x : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1) (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ)
    (H : ∀ (κ : Type) (_ : Fintype κ) (w z : κ → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, z i ∈ Set.Icc (-1:ℝ) 1) →
      (∀ k < n, |∑ i, w i * z i ^ k - ∑ i, ν i * x i ^ k| < δ) → ∑ i, w i * f (z i) ≤ M - δ) :
    ∃ Q : Polynomial ℝ, Q.degree < n ∧ (∀ t ∈ Set.Icc (-1:ℝ) 1, f t ≤ Q.eval t) ∧
      ∑ i, ν i * Q.eval (x i) = M := by
  classical
  set S : Set ((Fin n → ℝ) × ℝ) :=
    {p | ∃ t ∈ Set.Icc (-1:ℝ) 1, (∀ k : Fin n, p.1 k = t ^ (k:ℕ)) ∧ 0 ≤ p.2 ∧ p.2 ≤ f t} with hS
  set m : Fin n → ℝ := fun k => ∑ i, ν i * x i ^ (k:ℕ) with hm
  have hP : ((m, M) : (Fin n → ℝ) × ℝ) ∉ closure (convexHull ℝ S) := by
    intro hP
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 hP δ hδ
    obtain ⟨κ, _, w, z, hw, hw1, hz, hqs⟩ := mem_convexHull_iff_exists_fintype.1 hq
    choose t ht ht1 ht2 ht3 using hz
    rw [Prod.dist_eq, max_lt_iff] at hd
    have h1 := H κ _ w t hw hw1 ht ?_
    · have h2 : q.2 ≤ ∑ i, w i * f (t i) := by
        rw [← hqs, Prod.snd_sum]
        exact Finset.sum_le_sum fun i _ => by
          simpa using mul_le_mul_of_nonneg_left (ht3 i) (hw i)
      have h3 := hd.2
      rw [Real.dist_eq] at h3
      have := (abs_lt.1 h3).2
      simp only at this
      linarith
    · intro k hk
      have h3 := (dist_pi_lt_iff hδ).1 hd.1 ⟨k, hk⟩
      rw [dist_comm, Real.dist_eq] at h3
      have h4 : q.1 ⟨k, hk⟩ = ∑ i, w i * t i ^ k := by
        rw [← hqs, Prod.fst_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := ht1 i ⟨k, hk⟩
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        rw [this]
      rw [h4] at h3
      exact h3
  obtain ⟨φ, u, hφ1, hφ2⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S).closure isClosed_closure hP
  have h0 : ((m, 0) : (Fin n → ℝ) × ℝ) ∈ convexHull ℝ S := by
    have h1 : ((m, 0) : (Fin n → ℝ) × ℝ) = ∑ i, ν i • ((fun k : Fin n => x i ^ (k:ℕ), (0:ℝ)) : (Fin n → ℝ) × ℝ) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; funext k; simp [hm, Finset.sum_apply]
      · rw [Prod.snd_sum]; simp
    rw [h1]
    apply (convex_convexHull ℝ S).sum_mem (fun i _ => hν i) hν1
    intro i _
    apply subset_convexHull
    exact ⟨x i, hx i, fun k => rfl, le_refl _, hf0 _ (hx i)⟩
  set b : Fin n → ℝ := fun k => φ (Pi.single k 1, 0) with hb
  set c : ℝ := φ (0, 1) with hc
  have hφ : ∀ v s, φ (v, s) = ∑ k, v k * b k + s * c := by
    intro v s
    have h1 : ((v, s) : (Fin n → ℝ) × ℝ) = ∑ k, v k • ((Pi.single k 1, 0) : (Fin n → ℝ) × ℝ) + s • ((0, 1) : (Fin n → ℝ) × ℝ) := by
      apply Prod.ext
      · rw [Prod.fst_add, Prod.fst_sum]
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      · rw [Prod.snd_add, Prod.snd_sum]; simp
    rw [h1, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  have h1 := hφ1 _ (subset_closure h0)
  rw [hφ] at h1 hφ2
  have hc0 : 0 < c := by
    have : 0 < M * c := by linarith
    exact (pos_iff_pos_of_mul_pos this).1 hM
  refine ⟨Polynomial.C M + ∑ k : Fin n, Polynomial.C (b k / c) * (Polynomial.C (m k) - Polynomial.X ^ (k:ℕ)), ?_, ?_, ?_⟩
  · rw [← Polynomial.mem_degreeLT]
    have hC : ∀ r : ℝ, Polynomial.C r ∈ Polynomial.degreeLT ℝ n := by
      intro r
      rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hn)
    apply Submodule.add_mem _ (hC _)
    apply Submodule.sum_mem
    intro k _
    rw [← Polynomial.smul_eq_C_mul]
    apply Submodule.smul_mem
    apply Submodule.sub_mem _ (hC _)
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
    exact_mod_cast k.2
  · intro t ht
    have h2 := hφ1 ((fun k : Fin n => t ^ (k:ℕ)), f t) (subset_closure (subset_convexHull _ _
      ⟨t, ht, fun k => rfl, hf0 t ht, le_refl _⟩))
    rw [hφ] at h2
    have h3 := h2.trans hφ2
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    have h4 : c * (M + ∑ k : Fin n, b k / c * (m k - t ^ (k:ℕ))) =
        M * c + ∑ k, m k * b k - ∑ k : Fin n, t ^ (k:ℕ) * b k := by
      rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
    refine le_of_mul_le_mul_left ?_ hc0
    rw [h4]
    linarith
  · simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ k : Fin n, ∑ i, ν i * (b k / c * (m k - x i ^ (k:ℕ))) = 0 := by
      intro k
      have h5 : ∑ i, ν i * (b k / c * (m k - x i ^ (k:ℕ))) =
          b k / c * (m k * ∑ i, ν i - ∑ i, ν i * x i ^ (k:ℕ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h5, hν1]; simp [hm]
    simp [this]

noncomputable def rp (a b c e : ℂ) (k m : ℕ) : Polynomial ℂ :=
  (Polynomial.C c + Polynomial.C e * Polynomial.X)^k * (Polynomial.C a + Polynomial.C b * Polynomial.X)^m

noncomputable def tau (a b c e : ℂ) (k m : ℕ) : ℂ := (rp a b c e k m).coeff m

noncomputable def Tr (a b c e : ℂ) (j : ℕ) : ℂ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, tau a b c e p.1 p.2

lemma coeff_lin (f : Polynomial ℂ) (α β : ℂ) (i : ℕ) :
    (f * (Polynomial.C α + Polynomial.C β * Polynomial.X)).coeff (i+1) = α * f.coeff (i+1) + β * f.coeff i := by
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc, Polynomial.coeff_mul_X,
    Polynomial.coeff_mul_C]
  ring

lemma coeff_lin0 (f : Polynomial ℂ) (α β : ℂ) :
    (f * (Polynomial.C α + Polynomial.C β * Polynomial.X)).coeff 0 = α * f.coeff 0 := by
  rw [Polynomial.mul_coeff_zero]; simp; ring

lemma rp_succ_m (a b c e : ℂ) (k m : ℕ) : rp a b c e k (m+1) =
    rp a b c e k m * (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
  unfold rp; ring

lemma rp_succ_k (a b c e : ℂ) (k m : ℕ) : rp a b c e (k+1) m =
    rp a b c e k m * (Polynomial.C c + Polynomial.C e * Polynomial.X) := by
  unfold rp; ring

lemma rp_deg (a b c e : ℂ) (k m i : ℕ) (hi : k + m < i) : (rp a b c e k m).coeff i = 0 := by
  induction k generalizing i with
  | zero =>
    induction m generalizing i with
    | zero =>
      unfold rp
      simp only [pow_zero, mul_one]
      rw [Polynomial.coeff_one, if_neg (by omega)]
    | succ m ih =>
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i-1, by omega⟩
      rw [rp_succ_m, coeff_lin, ih _ (by omega), ih _ (by omega)]; simp
  | succ k ih =>
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i-1, by omega⟩
    rw [rp_succ_k, coeff_lin, ih _ (by omega), ih _ (by omega)]; simp

lemma tau_ss (a b c e : ℂ) (k m : ℕ) : tau a b c e (k+1) (m+1) =
    b * tau a b c e (k+1) m + c * tau a b c e k (m+1) - (b*c - a*e) * tau a b c e k m := by
  unfold tau
  rw [rp_succ_m a b c e (k+1) m, coeff_lin, rp_succ_m a b c e k m, coeff_lin, rp_succ_k a b c e k m, coeff_lin]
  ring

lemma tau_0s (a b c e : ℂ) (m : ℕ) : tau a b c e 0 (m+1) = b * tau a b c e 0 m := by
  unfold tau
  rw [rp_succ_m, coeff_lin, rp_deg _ _ _ _ _ _ _ (by omega)]; ring

lemma tau_s0 (a b c e : ℂ) (k : ℕ) : tau a b c e (k+1) 0 = c * tau a b c e k 0 := by
  unfold tau
  rw [rp_succ_k, coeff_lin0]

lemma tau_00 (a b c e : ℂ) : tau a b c e 0 0 = 1 := by unfold tau rp; simp

lemma Tr_ss (a b c e : ℂ) (j : ℕ) : Tr a b c e (j+2) = (b + c) * Tr a b c e (j+1) - (b*c-a*e) * Tr a b c e j := by
  have h1 : Tr a b c e (j+2) = tau a b c e 0 (j+2) + (tau a b c e (j+2) 0 +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, tau a b c e (p.1+1) (p.2+1)) := by
    unfold Tr
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  have h2 : Tr a b c e (j+1) = tau a b c e 0 (j+1) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, tau a b c e (p.1+1) p.2 := by
    unfold Tr; rw [Finset.Nat.sum_antidiagonal_succ]
  have h3 : Tr a b c e (j+1) = tau a b c e (j+1) 0 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, tau a b c e p.1 (p.2+1) := by
    unfold Tr; rw [Finset.Nat.sum_antidiagonal_succ']
  rw [add_mul]
  nth_rewrite 1 [h2]
  rw [h3, h1, tau_0s, tau_s0]
  simp only [tau_ss, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold Tr
  ring

lemma Tr_0 (a b c e : ℂ) : Tr a b c e 0 = 1 := by
  unfold Tr; simp [tau_00]

lemma Tr_1 (a b c e : ℂ) : Tr a b c e 1 = b + c := by
  unfold Tr
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp [tau_0s, tau_s0, tau_00]

noncomputable def Hh (u w : Polynomial ℂ) (j : ℕ) (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, Polynomial.C (f.coeff p.2) * (u ^ p.1 * w ^ p.2)

lemma Hh_lin (u w : Polynomial ℂ) (j : ℕ) (f : Polynomial ℂ) (hf : f.coeff (j+1) = 0) (α β : ℂ) :
    Hh u w (j+1) (f * (Polynomial.C α + Polynomial.C β * Polynomial.X)) =
      Hh u w j f * (Polynomial.C α * u + Polynomial.C β * w) := by
  have h2 : Hh u w j f * (Polynomial.C α * u) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (j+1),
      Polynomial.C (α * f.coeff p.2) * (u ^ p.1 * w ^ p.2) := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [hf, mul_zero, map_zero, zero_mul, zero_add]
    unfold Hh
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.C_mul]; ring
  have h3 : Hh u w j f * (Polynomial.C β * w) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
      Polynomial.C (β * f.coeff p.2) * (u ^ p.1 * w ^ (p.2+1)) := by
    unfold Hh
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.C_mul]; ring
  rw [mul_add (Hh u w j f), h2, h3]
  unfold Hh
  rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ']
  simp only [coeff_lin, coeff_lin0, Polynomial.C_add, add_mul, Finset.sum_add_distrib]
  ring

lemma Hh_rp (u w : Polynomial ℂ) (a b c e : ℂ) (k m : ℕ) : Hh u w (k+m) (rp a b c e k m) =
    (Polynomial.C c * u + Polynomial.C e * w)^k * (Polynomial.C a * u + Polynomial.C b * w)^m := by
  induction k with
  | zero =>
    induction m with
    | zero => unfold Hh rp; simp
    | succ m ih =>
      rw [rp_succ_m, ← add_assoc, Hh_lin _ _ _ _ (rp_deg _ _ _ _ _ _ _ (by omega)), ih]; ring
  | succ k ih =>
    rw [rp_succ_k, show k + 1 + m = (k + m) + 1 by ring, Hh_lin _ _ _ _ (rp_deg _ _ _ _ _ _ _ (by omega)), ih]; ring

lemma rp_mul (a b c e a' b' c' e' : ℂ) (k m : ℕ) :
    rp (a*c'+b*a') (a*e'+b*b') (c*c'+e*a') (c*e'+e*b') k m =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k+m), Polynomial.C ((rp a b c e k m).coeff p.2) * rp a' b' c' e' p.1 p.2 := by
  have h := Hh_rp (Polynomial.C c' + Polynomial.C e' * Polynomial.X) (Polynomial.C a' + Polynomial.C b' * Polynomial.X) a b c e k m
  unfold Hh at h
  refine Eq.trans ?_ h.symm
  unfold rp
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring

lemma Tr_mul (a b c e a' b' c' e' : ℂ) (j : ℕ) :
    Tr (a*c'+b*a') (a*e'+b*b') (c*c'+e*a') (c*e'+e*b') j =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
        (rp a b c e q.1 q.2).coeff p.2 * (rp a' b' c' e' p.1 p.2).coeff q.2 := by
  unfold Tr tau
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [rp_mul, Finset.HasAntidiagonal.mem_antidiagonal.1 hq, Polynomial.finset_sum_coeff]
  exact Finset.sum_congr rfl fun p _ => by rw [Polynomial.coeff_C_mul]

lemma rp_phase (a b c e ω : ℂ) (hω : ω ≠ 0) (k m i : ℕ) :
    (rp (a * ω⁻¹) b c (e * ω) k m).coeff i = ω^i * (ω^m)⁻¹ * (rp a b c e k m).coeff i := by
  have h : rp (a * ω⁻¹) b c (e * ω) k m * Polynomial.C (ω^m) = (rp a b c e k m).comp (Polynomial.C ω * Polynomial.X) := by
    unfold rp
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [mul_assoc, Polynomial.C_pow, ← mul_pow]
    congr 2
    · rw [Polynomial.C_mul]; ring
    · rw [Polynomial.C_mul]
      have : Polynomial.C ω⁻¹ * Polynomial.C ω = (1 : Polynomial ℂ) := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hω, Polynomial.C_1]
      linear_combination (Polynomial.C a) * this
  have h2 := congrArg (fun p => p.coeff i) h
  simp only [Polynomial.coeff_mul_C, Polynomial.comp_C_mul_X_coeff] at h2
  have : ω^m ≠ 0 := pow_ne_zero _ hω
  rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ this, h2]; ring

def uR : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => 2 * v
  | (j+2), v => 2 * v * uR (j+1) v - uR j v

lemma Tr_uR (a b c e : ℂ) (v : ℝ) (h1 : b + c = 2 * v) (h2 : b*c - a*e = 1) (j : ℕ) :
    Tr a b c e j = (uR j v : ℂ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Tr_0, uR]
  | one => simp [Tr_1, uR, h1]
  | more j ih1 ih2 => rw [Tr_ss, ih1, ih2, h1, h2, uR]; push_cast; ring

/-- diagonal entries -/
noncomputable def dd (x : ℝ) (k m : ℕ) : ℂ :=
  tau (Real.sqrt (1-x^2)) x (-x) (Real.sqrt (1-x^2)) k m

lemma sqc (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : ((Real.sqrt (1-x^2) : ℝ) : ℂ) * (Real.sqrt (1-x^2) : ℝ) = 1 - x^2 := by
  have : Real.sqrt (1-x^2) * Real.sqrt (1-x^2) = 1 - x^2 := Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])
  exact_mod_cast this

lemma dd_sum (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (j : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, dd x p.1 p.2 = if Even j then 1 else 0 := by
  have h : ∀ j, Tr (Real.sqrt (1-x^2)) x (-x) (Real.sqrt (1-x^2)) j = if Even j then 1 else 0 := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simp [Tr_0]
    | one => simp [Tr_1]
    | more j ih1 ih2 =>
      rw [Tr_ss, ih1, sqc x hx]
      have : Even (j+2) ↔ Even j := by simp [Nat.even_add]
      simp only [this]
      ring
  exact h j

lemma dd_poly (k m : ℕ) : ∃ P : Polynomial ℝ, P.degree ≤ ((k + m : ℕ) : WithBot ℕ) ∧
    ∀ x ∈ Set.Icc (-1:ℝ) 1, dd x k m = (P.eval x : ℝ) := by
  have key : ∀ N k m : ℕ, k + m = N → ∃ P : Polynomial ℝ, P.degree ≤ ((k + m : ℕ) : WithBot ℕ) ∧
    ∀ x ∈ Set.Icc (-1:ℝ) 1, dd x k m = (P.eval x : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro k m hkm
      have hX : ∀ (P : Polynomial ℝ) (d : ℕ), P.degree ≤ (d : WithBot ℕ) → (Polynomial.X * P).degree ≤ ((d+1 : ℕ) : WithBot ℕ) := by
        intro P d hP
        rw [mul_comm, Polynomial.degree_mul_X]; push_cast; gcongr
      match k, m with
      | 0, 0 => exact ⟨1, by simp [Polynomial.degree_one], fun x _ => by simp [dd, tau_00]⟩
      | 0, m+1 =>
        obtain ⟨P, h1, h2⟩ := ih (0+m) (by omega) 0 m rfl
        refine ⟨Polynomial.X * P, hX P _ h1, fun x hx => ?_⟩
        have := h2 x hx
        unfold dd at this ⊢
        rw [tau_0s, this]; simp
      | k+1, 0 =>
        obtain ⟨P, h1, h2⟩ := ih (k+0) (by omega) k 0 rfl
        refine ⟨-(Polynomial.X * P), by rw [Polynomial.degree_neg]; exact hX P _ h1, fun x hx => ?_⟩
        have := h2 x hx
        unfold dd at this ⊢
        rw [tau_s0, this]; simp
      | k+1, m+1 =>
        obtain ⟨P, h1, h2⟩ := ih (k+1+m) (by omega) (k+1) m rfl
        obtain ⟨P', h1', h2'⟩ := ih (k+(m+1)) (by omega) k (m+1) rfl
        obtain ⟨P'', h1'', h2''⟩ := ih (k+m) (by omega) k m rfl
        refine ⟨Polynomial.X * P - Polynomial.X * P' + P'', ?_, fun x hx => ?_⟩
        · refine (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
          · exact (hX P _ h1).trans (by exact_mod_cast (by omega))
          · exact (hX P' _ h1').trans (by exact_mod_cast (by omega))
          · exact h1''.trans (by exact_mod_cast (by omega))
        · have e1 := h2 x hx
          have e2 := h2' x hx
          have e3 := h2'' x hx
          unfold dd at e1 e2 e3 ⊢
          rw [tau_ss, e1, e2, e3, sqc x hx]
          simp
          ring
  exact key _ k m rfl

lemma int_exp (n : ℤ) : ∫ s in (0:ℝ)..(2*Real.pi), Complex.exp (Complex.I * s) ^ n = if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp
  · have h1 : ∀ s : ℝ, Complex.exp (Complex.I * s) ^ n = Complex.exp ((n * Complex.I) * s) := by
      intro s; rw [← Complex.exp_int_mul]; ring_nf
    simp only [h1]
    rw [integral_exp_mul_complex (by simp [h, Complex.I_ne_zero])]
    have h2 : Complex.exp (n * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
    rw [h2]; simp

lemma avg_uR (x y : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) (j : ℕ) :
    ((∫ s in (0:ℝ)..(2*Real.pi), uR j (x*y + Real.sqrt (1-x^2) * Real.sqrt (1-y^2) * Real.cos s) : ℝ) : ℂ) =
      2 * Real.pi * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, dd x p.1 p.2 * dd y p.1 p.2 := by
  set A := Real.sqrt (1-x^2) with hA
  set B := Real.sqrt (1-y^2) with hB
  have hAc := sqc x hx
  have hBc := sqc y hy
  rw [← hA] at hAc
  rw [← hB] at hBc
  rw [← intervalIntegral.integral_ofReal]
  have h1 : ∀ s : ℝ, ((uR j (x*y + A * B * Real.cos s) : ℝ) : ℂ) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
        ((rp A x (-x) A q.1 q.2).coeff p.2 * (rp B y (-y) B p.1 p.2).coeff q.2) *
          Complex.exp (Complex.I * s) ^ ((p.2:ℤ) - (q.2:ℤ)) := by
    intro s
    set ω := Complex.exp (Complex.I * s) with hω
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hc : (ω + ω⁻¹) = 2 * (Real.cos s : ℝ) := by
      rw [hω, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
      ring_nf
    have hmul := Tr_mul (A * ω⁻¹) x (-x) (A * ω) B y (-y) B j
    rw [← Tr_uR _ _ _ _ (x*y + A * B * Real.cos s) ?_ ?_ j, hmul]
    · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [rp_phase _ _ _ _ _ hω0, zpow_sub₀ hω0, zpow_natCast, zpow_natCast]
      ring
    · rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (A * B : ℂ) * hc
    · have h3 : ω⁻¹ * ω = 1 := inv_mul_cancel₀ hω0
      linear_combination (A * A * (B * B) + A*A*y*y : ℂ) * h3 * 1 + (B*B + y^2 : ℂ) * hAc + hBc
  simp only [h1]
  rw [intervalIntegral.integral_finset_sum]
  swap
  · intro q _
    apply Continuous.intervalIntegrable
    refine continuous_finset_sum _ fun p _ => continuous_const.mul ?_
    exact Continuous.zpow₀ (by fun_prop) _ (fun s => Or.inl (Complex.exp_ne_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [intervalIntegral.integral_finset_sum]
  swap
  · intro p _
    apply Continuous.intervalIntegrable
    refine continuous_const.mul ?_
    exact Continuous.zpow₀ (by fun_prop) _ (fun s => Or.inl (Complex.exp_ne_zero _))
  simp only [intervalIntegral.integral_const_mul, int_exp]
  rw [Finset.sum_eq_single q]
  · simp [dd, tau]; ring
  · intro p hp hpq
    rw [if_neg, Complex.ofReal_zero, mul_zero]
    intro h
    apply hpq
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    ext <;> omega
  · intro h; exact absurd hq h

def tR : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => v
  | (j+2), v => 2 * v * tR (j+1) v - tR j v

def wR : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | (j+2), v => 2 * v * wR (j+1) v - wR j v + 2

lemma tR_cos (k : ℕ) (θ : ℝ) : tR k (Real.cos θ) = Real.cos (k * θ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tR]
  | one => simp [tR]
  | more j ih1 ih2 =>
    rw [tR, ih1, ih2]
    have h1 : ((j+2 : ℕ) : ℝ) * θ = ((j+1 : ℕ):ℝ) * θ + θ := by push_cast; ring
    have h2 : (j : ℝ) * θ = ((j+1 : ℕ):ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

lemma tR_cosh (k : ℕ) (θ : ℝ) : tR k (Real.cosh θ) = Real.cosh (k * θ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tR]
  | one => simp [tR]
  | more j ih1 ih2 =>
    rw [tR, ih1, ih2]
    have h1 : ((j+2 : ℕ) : ℝ) * θ = ((j+1 : ℕ):ℝ) * θ + θ := by push_cast; ring
    have h2 : (j : ℝ) * θ = ((j+1 : ℕ):ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cosh_add, Real.cosh_sub]; ring

lemma wR_tR (k : ℕ) (v : ℝ) : wR k v * (1 - v) = 1 - tR k v := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tR, wR]
  | one => simp [tR, wR]
  | more j ih1 ih2 =>
    rw [tR, wR]; linear_combination 2 * v * ih2 - ih1

lemma tR_abs (k : ℕ) (v : ℝ) (hv : v ∈ Set.Icc (-1:ℝ) 1) : |tR k v| ≤ 1 := by
  rw [← Real.cos_arccos hv.1 hv.2, tR_cos]; exact Real.abs_cos_le_one _

lemma wR_one (k : ℕ) : wR k 1 = (k:ℝ)^2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [wR]
  | one => simp [wR]
  | more j ih1 ih2 => rw [wR, ih1, ih2]; push_cast; ring

lemma wR_nonneg (k : ℕ) (v : ℝ) (hv : v ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ wR k v := by
  rcases hv.2.eq_or_lt with h | h
  · rw [h, wR_one]; positivity
  · have h1 := wR_tR k v
    have h2 := (abs_le.1 (tR_abs k v hv)).2
    by_contra h3
    push Not at h3
    nlinarith

lemma wR_mul_le (k : ℕ) (v : ℝ) (hv : v ∈ Set.Icc (-1:ℝ) 1) : wR k v * (1 - v) ≤ 2 := by
  rw [wR_tR]; linarith [(abs_le.1 (tR_abs k v hv)).1]

lemma abs_sin_nat (k : ℕ) (x : ℝ) : |Real.sin (k * x)| ≤ k * |Real.sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((k+1 : ℕ) : ℝ) * x = k * x + x := by push_cast; ring
    rw [h1, Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    push_cast
    have h2 := Real.abs_cos_le_one x
    have h3 := Real.abs_cos_le_one (k*x)
    nlinarith [abs_nonneg (Real.sin (k*x)), abs_nonneg (Real.sin x)]

lemma wR_le (k : ℕ) (v : ℝ) (hv : v ∈ Set.Icc (-1:ℝ) 1) : wR k v ≤ (k:ℝ)^2 := by
  rcases hv.2.eq_or_lt with h | h
  · rw [h, wR_one]
  · have h1 := wR_tR k v
    set θ := Real.arccos v with hθ
    have h2 : v = Real.cos (2 * (θ/2)) := by rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos hv.1 hv.2]
    have h3 : tR k v = Real.cos (2 * (k * (θ/2))) := by rw [h2, tR_cos]; ring_nf
    rw [Real.cos_two_mul, Real.cos_sq'] at h2 h3
    have h4 := abs_sin_nat k (θ/2)
    have h5 : Real.sin (k*(θ/2))^2 ≤ (k:ℝ)^2 * Real.sin (θ/2)^2 := by
      rw [← sq_abs, ← sq_abs (Real.sin (θ/2)), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    have h6 : wR k v * (1-v) ≤ (k:ℝ)^2 * (1-v) := by
      rw [h1, h3, show 1 - v = 2 * Real.sin (θ/2)^2 by linarith]; nlinarith
    exact le_of_mul_le_mul_right h6 (by linarith)

lemma wR_gt (k : ℕ) (b : ℝ) (hb : 1 < b) : ((k:ℝ)+1)^2 ≤ wR (k+1) b ∧ 2*(k:ℝ)+3 < wR (k+2) b - wR (k+1) b := by
  induction k with
  | zero => constructor <;> simp [wR]; linarith
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : ((k:ℝ)+1+1)^2 ≤ wR (k+2) b := by nlinarith
    refine ⟨by push_cast; exact h3, ?_⟩
    rw [show k+1+2 = (k+1)+2 by ring, wR]
    rw [show k+1+1 = k+2 by ring]
    push_cast
    nlinarith [sq_nonneg ((k:ℝ)+1+1)]

lemma wR_nonneg' (k : ℕ) (b : ℝ) (hb : 1 < b) : 0 ≤ wR k b := by
  cases k with
  | zero => simp [wR]
  | succ k => exact (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)^2).trans (wR_gt k b hb).1

noncomputable def cv (b : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, wR p.2 b * uR p.1 v

lemma cv_ss (b v : ℝ) (k : ℕ) : cv b (k+2) v = wR (k+2) b + 2 * v * cv b (k+1) v - cv b k v := by
  unfold cv
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp only [uR, mul_sub, Finset.sum_sub_distrib]
  rw [mul_add, Finset.mul_sum]
  have : ∀ p : ℕ × ℕ, wR p.2 b * (2 * v * uR (p.1+1) v) = 2 * v * (wR p.2 b * uR (p.1+1) v) := fun p => by ring
  simp only [this]
  ring

lemma wR_diff (b v : ℝ) (k : ℕ) : wR (k+1) b - wR (k+1) v = 2 * (b - v) * cv b k v := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cv, wR]
  | one =>
    unfold cv
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [wR, uR]; ring
  | more k ih1 ih2 =>
    have e1 : ∀ v, wR (k+2+1) v = 2 * v * wR (k+2) v - wR (k+1) v + 2 := fun v => by rw [show k+2+1 = (k+1)+2 by ring, wR]
    rw [cv_ss, e1, e1]
    rw [show k+1+1 = k+2 by ring] at ih2
    linear_combination 2 * v * ih2 - ih1

lemma uR_cont (j : ℕ) : Continuous (uR j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const.mul continuous_id
  | more j ih1 ih2 => exact ((continuous_const.mul continuous_id).mul ih2).sub ih1

lemma tR_uR (j : ℕ) (v : ℝ) : 2 * tR (j+2) v = uR (j+2) v - uR j v := by
  induction j using Nat.twoStepInduction with
  | zero => simp [tR, uR]; ring
  | one => simp [tR, uR]; ring
  | more j ih1 ih2 =>
    rw [tR, uR]
    have h3 : uR (j+2) v = 2 * v * uR (j+1) v - uR j v := by rw [uR]
    rw [show j+1+2 = j+2+1 by ring] at ih2
    linear_combination 2 * v * ih2 - ih1 + h3

lemma tR_deriv (j : ℕ) (v : ℝ) : HasDerivAt (tR (j+1)) ((j+1) * uR j v) v := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have h2 : tR (0+1) = fun y => y := by funext y; simp [tR]
    rw [h2]
    exact (hasDerivAt_id' v).congr_deriv (by simp [uR])
  | one =>
    have h := ((((hasDerivAt_id' v).const_mul 2).mul (hasDerivAt_id' v)).sub_const 1)
    have h2 : tR (1+1) = fun y => (2 * y) * y - 1 := by funext y; simp [tR]
    rw [h2]
    exact h.congr_deriv (by simp only [uR]; push_cast; ring)
  | more j ih1 ih2 =>
    have h := (((hasDerivAt_id' v).const_mul 2).mul ih2).sub ih1
    have h2 : tR (j+2+1) = fun y => (2 * y) * tR (j+1+1) y - tR (j+1) y := by funext y; rw [tR]
    rw [h2]
    refine h.congr_deriv ?_
    have h3 := tR_uR j v
    have h4 : uR (j+2) v = 2 * v * uR (j+1) v - uR j v := by rw [uR]
    push_cast
    linear_combination h3 - ((j:ℝ)+2) * h4

lemma tR_one (k : ℕ) : tR k 1 = 1 ∧ tR k (-1) = (-1)^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tR]
  | one => simp [tR]
  | more j ih1 ih2 => rw [tR, tR, ih1.1, ih1.2, ih2.1, ih2.2]; constructor <;> ring

lemma uR_int (j : ℕ) : ∫ v in (-1:ℝ)..1, uR j v = if Even j then 2 / ((j:ℝ)+1) else 0 := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun v _ => tR_deriv j v) ((continuous_const.mul (uR_cont j)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, (tR_one _).1, (tR_one _).2] at h1
  have h2 : (j:ℝ)+1 ≠ 0 := by positivity
  split_ifs with h
  · rw [pow_succ, h.neg_one_pow] at h1
    rw [eq_div_iff h2]; linarith
  · rw [pow_succ, (Nat.not_even_iff_odd.1 h).neg_one_pow] at h1
    have : ((j:ℝ)+1) * ∫ v in (-1:ℝ)..1, uR j v = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h2

lemma gamma_lt : Real.eulerMascheroniConstant < 0.594 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 32
  rw [Real.eulerMascheroniSeq', if_neg (by norm_num)] at h
  have h1 : Real.log ((32:ℕ):ℝ) = 5 * Real.log 2 := by
    rw [show ((32:ℕ):ℝ) = 2^5 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have h3 : ((harmonic 32 : ℚ) : ℝ) < 4.059 := by
    have : harmonic 32 < 4.059 := by simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact_mod_cast (by have := (Rat.cast_lt (K := ℝ)).2 this; simpa using this)
  rw [h1] at h
  linarith

lemma cosh31 : 11.09 ≤ Real.cosh 3.1 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 3.1 = Real.exp 1 ^ 3 * Real.exp 0.1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h3 : 1.105 ≤ Real.exp 0.1 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 0.1) (by norm_num); linarith
  have h4 : (20.08:ℝ) ≤ Real.exp 1 ^ 3 := by
    have : (2.7182:ℝ)^3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith [show (20.08:ℝ) ≤ 2.7182^3 by norm_num]
  rw [Real.cosh_eq, h2]
  have := Real.exp_pos (-3.1)
  nlinarith

lemma logs : Real.log (1.001 * (Real.pi/2)) ≤ 0.455 ∧ Real.log (1 + (1.001 * (Real.pi/2))^2) ≤ 1.25 := by
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_gt_d4
  constructor
  · rw [Real.log_le_iff_le_exp (by positivity)]
    have := Real.sum_le_exp_of_nonneg (x := 0.455) (by norm_num) 5
    refine le_trans ?_ this
    norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · rw [Real.log_le_iff_le_exp (by positivity)]
    have := Real.sum_le_exp_of_nonneg (x := 1.25) (by norm_num) 8
    refine le_trans ?_ this
    norm_num [Finset.sum_range_succ, Nat.factorial]
    nlinarith

lemma tan_ev : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → Real.tan (Real.pi/(2*n)) ≤ 1.001 * (Real.pi/(2*n)) ∧ Real.pi/(2*n) < 1 := by
  have h : HasDerivAt Real.tan 1 0 := by simpa using Real.hasDerivAt_tan (x := 0) (by simp)
  have h2 := h.isLittleO.def (c := 0.001) (by norm_num)
  have h3 : Filter.Tendsto (fun n : ℕ => Real.pi/(2*(n:ℝ))) Filter.atTop (nhds 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (Real.pi/2))
    refine this.congr fun n => ?_
    rw [div_div]
  have h4 := (h3.eventually h2).and (h3.eventually (gt_mem_nhds one_pos))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h4
  refine ⟨N+2, by omega, fun n hn => ?_⟩
  obtain ⟨h5, h6⟩ := hN n (by omega)
  refine ⟨?_, h6⟩
  have h0 : 0 ≤ Real.pi/(2*(n:ℝ)) := by positivity
  simp only [Real.tan_zero, sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg h0] at h5
  linarith [(abs_le.1 h5).2]

lemma mom_err {ι κ : Type} [Fintype ι] [Fintype κ] (n : ℕ) (p : Polynomial ℝ) (hp : p.degree < n)
    (ν x : ι → ℝ) (w z : κ → ℝ) (δ : ℝ)
    (h : ∀ k < n, |∑ i, w i * z i ^ k - ∑ i, ν i * x i ^ k| < δ) :
    |∑ i, w i * p.eval (z i) - ∑ i, ν i * p.eval (x i)| ≤ δ * ∑ k ∈ Finset.range n, |p.coeff k| := by
  have e : ∀ t, p.eval t = ∑ k ∈ Finset.range n, p.coeff k * t^k := by
    intro t
    rcases eq_or_ne p 0 with h0 | h0
    · simp [h0]
    · exact Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h0).2 hp) t
  have h1 : ∑ i, w i * p.eval (z i) - ∑ i, ν i * p.eval (x i) =
      ∑ k ∈ Finset.range n, p.coeff k * (∑ i, w i * z i ^ k - ∑ i, ν i * x i ^ k) := by
    simp only [e, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h k (Finset.mem_range.1 hk)).le (abs_nonneg _)

lemma dual_K {α : Type} (T : Finset α) (c : α → ℝ) (P : α → Polynomial ℝ) (hc : ∀ t ∈ T, 0 ≤ c t)
    (n : ℕ) (hn : 1 ≤ n) (hdeg : ∀ t ∈ T, (P t).degree < n) (D : ℝ) (hD : 0 < D)
    (hE : ∀ (κ : Type) (_ : Fintype κ) (w z : κ → ℝ), (∀ i, z i ∈ Set.Icc (-1:ℝ) 1) →
      D * (∑ i, w i)^2 ≤ ∑ t ∈ T, c t * (∑ i, w i * (P t).eval (z i))^2)
    (hpos : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 < ∑ t ∈ T, c t * ((P t).eval x * (P t).eval y))
    {ι : Type} [Fintype ι] (ν x : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (-1:ℝ) 1) (M : ℝ) (hM : 1 / D < M) :
    ∃ Q : Polynomial ℝ, Q.degree < n ∧ (∀ t ∈ Set.Icc (-1:ℝ) 1,
      1 / (∑ i, ν i * ∑ s ∈ T, c s * ((P s).eval t * (P s).eval (x i))) ≤ Q.eval t) ∧
      ∑ i, ν i * Q.eval (x i) = M := by
  set V : ℝ → ℝ := fun t => ∑ i, ν i * ∑ s ∈ T, c s * ((P s).eval t * (P s).eval (x i)) with hV
  have hVc : Continuous V := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
    exact continuous_const.mul ((P s).continuous.mul continuous_const)
  have hVpos : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < V t := by
    intro t ht
    obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, 0 < ν i := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonpos hcon
      linarith
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hν i) (hpos t ht _ (hx i)).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hpos t ht _ (hx i))⟩
  have hfc : ContinuousOn (fun t => 1 / V t) (Set.Icc (-1:ℝ) 1) :=
    continuousOn_const.div hVc.continuousOn fun t ht => (hVpos t ht).ne'
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 (by constructor <;> norm_num))
  set G : ℝ → ℝ := fun t => ∑ s ∈ T, c s * (|(P s).eval t| * ∑ k ∈ Finset.range n, |(P s).coeff k|) with hG
  have hGc : Continuous G := by
    refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
    exact (P s).continuous.abs.mul continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hGc.continuousOn (s := Set.Icc (-1:ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
  have hMpos : 0 < M := (by positivity : (0:ℝ) < 1/D).trans hM
  obtain ⟨δ, hδ, hδM⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + C * δ * F) / D ≤ M - δ := by
    refine ⟨(M - 1/D) / (1 + C * F / D), div_pos (by linarith) (by positivity), ?_⟩
    have h1 : (0:ℝ) < 1 + C * F / D := by positivity
    have h2 : (M - 1/D) / (1 + C * F / D) * (1 + C * F / D) = M - 1/D := div_mul_cancel₀ _ h1.ne'
    set δ := (M - 1/D) / (1 + C * F / D)
    have h3 : (1 + C * δ * F) / D = 1/D + δ * (C * F / D) := by field_simp
    rw [h3]; linarith
  refine duality n hn (fun t => 1 / V t) (fun t ht => (div_pos one_pos (hVpos t ht)).le) ν x hν hν1 hx M δ hMpos hδ ?_
  intro κ instκ w z hw hw1 hz hmom
  refine le_trans ?_ hδM
  set f : κ → ℝ := fun i => 1 / V (z i) with hf
  have hf0 : ∀ i, 0 < f i := fun i => div_pos one_pos (hVpos _ (hz i))
  have hfF : ∀ i, f i ≤ F := fun i => (le_abs_self _).trans (hF _ (hz i))
  set S := ∑ i, w i * f i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf0 i).le
  have hKw : ∀ i, ∑ j, w j * ∑ s ∈ T, c s * ((P s).eval (z i) * (P s).eval (z j)) ≤ V (z i) + C * δ := by
    intro i
    have e1 : ∀ (β : Type) (_ : Fintype β) (a y : β → ℝ), ∑ j, a j * ∑ s ∈ T, c s * ((P s).eval (z i) * (P s).eval (y j)) =
        ∑ s ∈ T, c s * ((P s).eval (z i) * ∑ j, a j * (P s).eval (y j)) := by
      intro β _ a y
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : V (z i) = ∑ s ∈ T, c s * ((P s).eval (z i) * ∑ j, ν j * (P s).eval (x j)) := e1 ι _ ν x
    rw [e1 κ _ w z, e2, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    have h3 : G (z i) * δ ≤ C * δ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC _ (hz i))) hδ.le
    refine le_trans ?_ h3
    simp only [hG]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [← mul_sub, ← mul_sub, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hc s hs)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [mul_comm]
    exact mom_err n (P s) (hdeg s hs) ν x w z δ hmom
  have h1 := hE κ instκ (fun i => w i * f i) z hz
  have h2 : ∑ t ∈ T, c t * (∑ i, w i * f i * (P t).eval (z i))^2 =
      ∑ i, ∑ j, (w i * f i) * (w j * f j) * ∑ s ∈ T, c s * ((P s).eval (z i) * (P s).eval (z j)) := by
    have h20 : ∀ t, c t * (∑ i, w i * f i * (P t).eval (z i))^2 =
        ∑ i, ∑ j, (w i * f i) * (w j * f j) * (c t * ((P t).eval (z i) * (P t).eval (z j))) := by
      intro t
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h20]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  set K : κ → κ → ℝ := fun i j => ∑ s ∈ T, c s * ((P s).eval (z i) * (P s).eval (z j)) with hK
  have hKs : ∀ i j, K i j = K j i := fun i j => Finset.sum_congr rfl fun s _ => by ring
  have hK0 : ∀ i j, 0 ≤ K i j := fun i j => (hpos _ (hz i) _ (hz j)).le
  have h3 : ∑ i, ∑ j, (w i * f i) * (w j * f j) * K i j ≤ ∑ i, ∑ j, w i * w j * (f i)^2 * K i j := by
    have h4 : ∑ i, ∑ j, w i * w j * (f j)^2 * K i j = ∑ i, ∑ j, w i * w j * (f i)^2 * K i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hKs j i]; ring
    have h5 : ∑ i, ∑ j, ((w i * f i) * (w j * f j) * K i j + (w i * f i) * (w j * f j) * K i j) ≤
        ∑ i, ∑ j, (w i * w j * (f i)^2 * K i j + w i * w j * (f j)^2 * K i j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have : 0 ≤ w i * w j * K i j * (f i - f j)^2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hw j)) (hK0 i j)) (sq_nonneg _)
      nlinarith
    simp only [Finset.sum_add_distrib] at h5
    rw [h4] at h5
    linarith
  have h6 : ∑ i, ∑ j, w i * w j * (f i)^2 * K i j ≤ S + C * δ * F * S := by
    have h7 : S + C * δ * F * S = ∑ i, (w i * f i + C * δ * F * (w i * f i)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h7]
    refine Finset.sum_le_sum fun i _ => ?_
    have h8 : ∑ j, w i * w j * (f i)^2 * K i j = w i * (f i)^2 * ∑ j, w j * K i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h8]
    have h9 : f i * V (z i) = 1 := by simp only [hf]; exact div_mul_cancel₀ _ (hVpos _ (hz i)).ne'
    calc w i * (f i)^2 * ∑ j, w j * K i j ≤ w i * (f i)^2 * (V (z i) + C * δ) :=
          mul_le_mul_of_nonneg_left (hKw i) (mul_nonneg (hw i) (sq_nonneg _))
      _ = w i * f i * (f i * V (z i)) + C * δ * f i * (w i * f i) := by ring
      _ ≤ w i * f i + C * δ * F * (w i * f i) := by
          rw [h9, mul_one]
          have : C * δ * f i ≤ C * δ * F := mul_le_mul_of_nonneg_left (hfF i) (by positivity)
          have := mul_le_mul_of_nonneg_right this (mul_nonneg (hw i) (hf0 i).le)
          linarith
  have h10 : D * S^2 ≤ S + C * δ * F * S := (h1.trans_eq h2).trans (h3.trans h6)
  change S ≤ _
  rw [le_div_iff₀ hD]
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · have : S * (S * D) ≤ S * (1 + C * δ * F) := by nlinarith
    exact le_of_mul_le_mul_left this h

lemma lag {n : ℕ} (X : Fin n → ℝ) (hX : Function.Injective X) (p : Polynomial ℝ) (hp : p.degree < n) (x : ℝ) :
    p.eval x = ∑ i, p.eval (X i) * ∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j) := by
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := X) (f := p) (hX.injOn) (by simpa using hp)
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor]; ring

lemma final_length {α : Type} (T : Finset α) (c : α → ℝ) (P : α → Polynomial ℝ) (hc : ∀ t ∈ T, 0 ≤ c t)
    (n : ℕ) (hn : 1 ≤ n) (hdeg : ∀ t ∈ T, (P t).degree < n) (D : ℝ) (hD : 0 < D)
    (hE : ∀ (κ : Type) (_ : Fintype κ) (w z : κ → ℝ), (∀ i, z i ∈ Set.Icc (-1:ℝ) 1) →
      D * (∑ i, w i)^2 ≤ ∑ t ∈ T, c t * (∑ i, w i * (P t).eval (z i))^2)
    (hpos : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 < ∑ t ∈ T, c t * ((P t).eval x * (P t).eval y))
    (hN : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∃ p : Polynomial ℝ, p.degree < n ∧ 1 ≤ p.eval x ∧
      ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval y ∧
        |x - y| * ∑ t ∈ T, c t * ((P t).eval x * (P t).eval y) ≤ 1 - p.eval y / 2)
    (X : Fin n → ℝ) (hX : IsRow X) (u : ℝ) :
    2 - Real.pi * max (u - 1/2) 0 / D ≤ superlevelLength X u := by
  obtain ⟨hinj, hXI⟩ := hX
  set Dn : Fin n → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (X i - X j) with hDn
  have hDn0 : ∀ i, Dn i ≠ 0 := by
    intro i
    refine Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => ?_
    exact (Finset.ne_of_mem_erase hj) (hinj h.symm)
  set N : ℝ → ℝ := fun x => ∏ j, (x - X j) with hNd
  have hprod : ∀ x, (∀ i, x ≠ X i) → ∀ i, ∏ j ∈ Finset.univ.erase i, (x - X j) / (X i - X j) = N x * (1 / Dn i / (x - X i)) := by
    intro x hx i
    have h1 : N x = (x - X i) * ∏ j ∈ Finset.univ.erase i, (x - X j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => x - X j) (Finset.mem_univ i)).symm
    have h2 : x - X i ≠ 0 := sub_ne_zero.2 (hx i)
    have h3 := hDn0 i
    rw [Finset.prod_div_distrib, h1]
    change _ / Dn i = _
    field_simp
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S : ℝ := ∑ i, 1 / |Dn i| with hS
  have hS0 : 0 < S := Finset.sum_pos (fun i _ => div_pos one_pos (abs_pos.2 (hDn0 i))) Finset.univ_nonempty
  set ν : Fin n → ℝ := fun i => 1 / |Dn i| / S with hν
  have hν0 : ∀ i, 0 ≤ ν i := fun i => by positivity
  have hν1 : ∑ i, ν i = 1 := by
    simp only [hν]; rw [← Finset.sum_div]; exact div_self hS0.ne'
  have hNpos : ∀ x, (∀ i, x ≠ X i) → 0 < |N x| := fun x hx =>
    abs_pos.2 (Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hx j))
  set V : ℝ → ℝ := fun t => ∑ i, ν i * ∑ s ∈ T, c s * ((P s).eval t * (P s).eval (X i)) with hV
  have hVpos : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < V t := by
    intro t ht
    refine Finset.sum_pos (fun i _ => mul_pos ?_ (hpos t ht _ (hXI i))) Finset.univ_nonempty
    exact div_pos (div_pos one_pos (abs_pos.2 (hDn0 i))) hS0
  have key : ∀ x ∈ Set.Icc (-1:ℝ) 1, (∀ i, x ≠ X i) → lebesgueFunction X x ≤ u →
      |N x| * S * V x ≤ u - 1/2 := by
    intro x hx hxX hL
    obtain ⟨p, hpd, hp1, hp2⟩ := hN x hx
    have e1 : lebesgueFunction X x = |N x| * S * ∑ i, ν i * (1 / |x - X i|) := by
      unfold lebesgueFunction
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hprod x hxX i, abs_mul, abs_div, abs_div, abs_one]
      simp only [hν]
      field_simp
    have e2 : p.eval x ≤ |N x| * S * ∑ i, ν i * (p.eval (X i) * (1 / |x - X i|)) := by
      rw [lag X hinj p hpd x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [hprod x hxX i, abs_mul, abs_mul, abs_div, abs_div, abs_one, abs_of_nonneg (hp2 _ (hXI i)).1]
      simp only [hν]
      field_simp
    have e3 : V x + (∑ i, ν i * (p.eval (X i) * (1 / |x - X i|))) / 2 ≤ ∑ i, ν i * (1 / |x - X i|) := by
      simp only [hV]
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : 0 < |x - X i| := abs_pos.2 (sub_ne_zero.2 (hxX i))
      have h3 := (hp2 _ (hXI i)).2
      set KK := ∑ s ∈ T, c s * ((P s).eval x * (P s).eval (X i))
      have h4 : KK ≤ (1 - p.eval (X i) / 2) / |x - X i| := by
        rw [le_div_iff₀ h2]; linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (hν0 i)
      have h6 : ν i * ((1 - p.eval (X i) / 2) / |x - X i|) = ν i * (1 / |x - X i|) - ν i * (p.eval (X i) * (1 / |x - X i|)) / 2 := by
        ring
      linarith
    have hA : 0 < |N x| * S := mul_pos (hNpos x hxX) hS0
    have e4 := mul_le_mul_of_nonneg_left e3 hA.le
    rw [mul_add] at e4
    rw [e1] at hL
    have : |N x| * S * ((∑ i, ν i * (p.eval (X i) * (1 / |x - X i|))) / 2) = (|N x| * S * (∑ i, ν i * (p.eval (X i) * (1 / |x - X i|)))) / 2 := by ring
    linarith
  set B0 : Set ℝ := {x | x ∈ Set.Icc (-1:ℝ) 1 ∧ lebesgueFunction X x ≤ u} with hB0
  have hfin : ∀ s : Set ℝ, s ⊆ Set.Icc (-1:ℝ) 1 → MeasureTheory.volume s ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top (by simp) (MeasureTheory.measure_mono hs)
  have hsum : 2 ≤ superlevelLength X u + (MeasureTheory.volume B0).toReal := by
    unfold superlevelLength
    rw [← ENNReal.toReal_add (hfin _ fun x hx => hx.1) (hfin _ fun x hx => hx.1)]
    have h1 : (MeasureTheory.volume (Set.Icc (-1:ℝ) 1)).toReal = 2 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal] <;> norm_num
    rw [← h1]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ fun x hx => hx.1, hfin _ fun x hx => hx.1⟩) ?_
    refine le_trans (MeasureTheory.measure_mono ?_) (MeasureTheory.measure_union_le _ _)
    intro x hx
    rcases lt_or_ge u (lebesgueFunction X x) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hR0 : MeasureTheory.volume (Set.range X) = 0 := (Set.finite_range X).measure_zero _
  have hsub : ∀ E : Set ℝ, (∀ x ∈ B0, (∀ i, x ≠ X i) → x ∈ E) → E ⊆ Set.Icc (-1:ℝ) 1 →
      (MeasureTheory.volume B0).toReal ≤ (MeasureTheory.volume E).toReal := by
    intro E hE hEI
    refine ENNReal.toReal_mono (hfin _ hEI) ?_
    calc MeasureTheory.volume B0 ≤ MeasureTheory.volume (E ∪ Set.range X) := by
          refine MeasureTheory.measure_mono fun x hx => ?_
          by_cases h : ∀ i, x ≠ X i
          · exact Or.inl (hE x hx h)
          · push Not at h
            obtain ⟨i, hi⟩ := h
            exact Or.inr ⟨i, hi.symm⟩
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ = _ := by rw [hR0, add_zero]
  rcases le_or_gt u (1/2) with hu | hu
  · have h1 := hsub ∅ (fun x hx hxX => by
      have h2 := key x hx.1 hxX hx.2
      have h3 := mul_pos (mul_pos (hNpos x hxX) hS0) (hVpos x hx.1)
      exact absurd h3 (by linarith)) (Set.empty_subset _)
    rw [max_eq_right (by linarith)]
    simp at h1
    simp
    linarith
  · have hr : 0 < u - 1/2 := by linarith
    rw [max_eq_left hr.le]
    set r := u - 1/2 with hrd
    have hpi := Real.pi_pos
    suffices h : ∀ ε : ℝ, 0 < ε → (MeasureTheory.volume B0).toReal ≤ Real.pi * r / D + ε by
      have := le_of_forall_pos_le_add h
      linarith
    intro ε hε
    obtain ⟨Q, hQd, hQ1, hQ2⟩ := dual_K T c P hc n hn hdeg D hD hE hpos ν X hν0 hν1 hXI
      (1/D + ε / (Real.pi * r)) (by have : 0 < ε / (Real.pi * r) := by positivity
                                    linarith)
    have hQpos : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < Q.eval t := fun t ht =>
      lt_of_lt_of_le (div_pos one_pos (hVpos t ht)) (hQ1 t ht)
    set a : Fin n → ℝ := fun i => Q.eval (X i) * (1 / Dn i / S) with ha
    have hab : ∑ i, |a i| = 1/D + ε / (Real.pi * r) := by
      rw [← hQ2]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ha, hν]
      rw [abs_mul, abs_div, abs_div, abs_one, abs_of_pos hS0, abs_of_pos (hQpos _ (hXI i))]
      ring
    have h1 := boole X a (1/r) (by positivity)
    rw [hab] at h1
    have h2 : Real.pi / (1/r) * (1/D + ε / (Real.pi * r)) = Real.pi * r / D + ε := by
      field_simp
    rw [h2] at h1
    refine le_trans (hsub _ ?_ fun x hx => hx.1) h1
    intro x hx hxX
    refine ⟨hx.1, hxX, ?_⟩
    have h3 := key x hx.1 hxX hx.2
    have hA : 0 < |N x| * S := mul_pos (hNpos x hxX) hS0
    have h4 : Q.eval x = N x * S * ∑ i, a i / (x - X i) := by
      rw [lag X hinj Q hQd x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hprod x hxX i]
      simp only [ha]
      field_simp
    have h5 : Q.eval x = |N x| * S * |∑ i, a i / (x - X i)| := by
      rw [← abs_of_pos (hQpos x hx.1), h4, abs_mul, abs_mul, abs_of_pos hS0]
    have h6 := hQ1 x hx.1
    have hv := hVpos x hx.1
    change 1 / V x ≤ _ at h6
    rw [h5, div_le_iff₀ hv] at h6
    rw [div_le_iff₀ hr]
    have h7 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (∑ i, a i / (x - X i)))
    linarith

lemma int_pois (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    ∫ s in (0:ℝ)..(2*Real.pi), (1 - r^2) / (1 + r^2 - 2 * r * Real.cos s) = 2 * Real.pi := by
  set f : ℂ → ℂ := fun z => (1 + r * z) / (1 - r * z) with hf
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → (1 - r * z) ≠ 0 := by
    intro z hz h
    have h1 : (r:ℂ) * z = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, norm_one] at h2
    nlinarith [norm_nonneg z]
  have hd : DiffContOnCl ℂ f (Metric.ball 0 |1|) := by
    rw [abs_one]
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (hne z (by simpa using hz))
  have h1 := hd.circleAverage
  rw [Real.circleAverage_def] at h1
  have hpi := Real.pi_pos
  have hc : Continuous fun s : ℝ => f (circleMap 0 1 s) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun s => hne _ (by simp)
  have h2 := congrArg Complex.re h1
  rw [Complex.real_smul, Complex.re_ofReal_mul] at h2
  have h3 := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (2*Real.pi))
  simp only [Complex.reCLM_apply] at h3
  rw [← h3] at h2
  have h4 : ∀ s : ℝ, (f (circleMap 0 1 s)).re = (1 - r^2) / (1 + r^2 - 2 * r * Real.cos s) := by
    intro s
    have h5 : circleMap 0 1 s = (Real.cos s : ℂ) + Real.sin s * Complex.I := by
      simp [circleMap, Complex.exp_mul_I]
    have h6 := Real.sin_sq_add_cos_sq s
    simp only [hf]
    rw [h5, Complex.div_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring_nf
    ring_nf at h6
    have h7 : 1 - r * Real.cos s * 2 + r^2 * Real.cos s^2 + r^2 * Real.sin s^2 = 1 - r * Real.cos s * 2 + r^2 := by
      linear_combination r^2 * h6
    rw [h7]
    linear_combination (-(r^2 * (1 - r * Real.cos s * 2 + r^2)⁻¹)) * h6
  simp only [h4] at h2
  have h8 : (f 0).re = 1 := by simp [hf]
  rw [h8] at h2
  field_simp at h2
  linarith

lemma int_cos (α β : ℝ) (hβ : 0 ≤ β) (hαβ : β < α) :
    ∫ s in (0:ℝ)..(2*Real.pi), 1 / (α - β * Real.cos s) = 2 * Real.pi / Real.sqrt (α^2 - β^2) := by
  have h0 : 0 < α^2 - β^2 := by nlinarith
  set σ := Real.sqrt (α^2 - β^2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 h0
  have hσ2 : σ^2 = α^2 - β^2 := Real.sq_sqrt h0.le
  have hs : 0 < α + σ := by linarith
  have hr0 : 0 ≤ β / (α + σ) := by positivity
  have hr1 : β / (α + σ) < 1 := by rw [div_lt_one hs]; linarith
  have h1 := int_pois _ hr0 hr1
  have h2 : ∀ s, (1 - (β / (α + σ))^2) / (1 + (β / (α + σ))^2 - 2 * (β / (α + σ)) * Real.cos s) = σ * (1 / (α - β * Real.cos s)) := by
    intro s
    have h3 : 0 < α - β * Real.cos s := by nlinarith [Real.cos_le_one s]
    have h4 : 1 - (β / (α + σ))^2 = 2 * σ / (α + σ) := by
      field_simp; linear_combination -hσ2
    have h5 : 1 + (β / (α + σ))^2 - 2 * (β / (α + σ)) * Real.cos s = 2 * (α - β * Real.cos s) / (α + σ) := by
      field_simp; linear_combination hσ2
    rw [h4, h5]; field_simp
  simp only [h2, intervalIntegral.integral_const_mul] at h1
  rw [eq_div_iff hσ0.ne']; linarith

lemma wR_poly (k : ℕ) : ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ v, p.eval v = wR (k+1) v := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp, by simp [wR]⟩
  | one => exact ⟨2 * Polynomial.X + 2, by compute_degree, by intro v; simp [wR]⟩
  | more k ih1 ih2 =>
    obtain ⟨p, hp, hp'⟩ := ih1
    obtain ⟨q, hq, hq'⟩ := ih2
    refine ⟨Polynomial.C 2 * Polynomial.X * q - p + Polynomial.C 2, ?_, fun v => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by omega))) (by simp))
      refine Polynomial.natDegree_mul_le.trans ?_
      have : (Polynomial.C (2:ℝ) * Polynomial.X).natDegree ≤ 1 := by compute_degree
      omega
    · rw [show k+2+1 = (k+1)+2 by ring, wR]
      simp [hp', hq']

lemma mono_split (x : ℝ) (k : ℕ) : ∃ A B : Polynomial ℝ, A.natDegree ≤ k+1 ∧ B.natDegree ≤ k ∧
    ∀ y r : ℝ, r^2 = (1-x^2)*(1-y^2) → (x*y + r)^(k+1) = A.eval y + B.eval y * r := by
  induction k with
  | zero => exact ⟨Polynomial.C x * Polynomial.X, 1, by compute_degree, by simp, fun y r _ => by simp⟩
  | succ k ih =>
    obtain ⟨A, B, hA, hB, h⟩ := ih
    refine ⟨(Polynomial.C x * Polynomial.X) * A + (Polynomial.C (1-x^2) * (1 - Polynomial.X^2)) * B,
      A + (Polynomial.C x * Polynomial.X) * B, ?_, ?_, fun y r hr => ?_⟩
    · have h1 : (Polynomial.C x * Polynomial.X).natDegree ≤ 1 := by compute_degree
      have h2 : (Polynomial.C (1-x^2) * (1 - Polynomial.X^2)).natDegree ≤ 2 := by compute_degree
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
      · refine Polynomial.natDegree_mul_le.trans ?_
        omega
    · have h1 : (Polynomial.C x * Polynomial.X).natDegree ≤ 1 := by compute_degree
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hA ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      omega
    · rw [pow_succ, h y r hr]
      simp
      linear_combination (B.eval y) * hr

lemma even_poly (x : ℝ) (m : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ m) : ∃ q : Polynomial ℝ, q.natDegree ≤ m ∧
    ∀ y r : ℝ, r^2 = (1-x^2)*(1-y^2) → q.eval y = p.eval (x*y + r) + p.eval (x*y - r) := by
  have key : ∀ k : ℕ, ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧
      ∀ y r : ℝ, r^2 = (1-x^2)*(1-y^2) → q.eval y = (x*y + r)^k + (x*y - r)^k := by
    intro k
    cases k with
    | zero => exact ⟨Polynomial.C 2, by simp, fun y r _ => by norm_num⟩
    | succ k =>
      obtain ⟨A, B, hA, hB, h⟩ := mono_split x k
      refine ⟨Polynomial.C 2 * A, (Polynomial.natDegree_C_mul_le _ _).trans hA, fun y r hr => ?_⟩
      have h1 := h y r hr
      have h2 := h y (-r) (by rw [neg_sq]; exact hr)
      rw [sub_eq_add_neg, h1, h2]; simp; ring
  choose q hq hq' using key
  refine ⟨∑ k ∈ Finset.range (m+1), Polynomial.C (p.coeff k) * q k, ?_, fun y r hr => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have := Finset.mem_range.1 hk
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hq k).trans (by omega))
  · have e : ∀ t, p.eval t = ∑ i ∈ Finset.range (m+1), p.coeff i * t^i := fun t =>
      Polynomial.eval_eq_sum_range' (by omega) t
    rw [e, e, ← Finset.sum_add_distrib, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hq' k y r hr]; ring

noncomputable def Pd (k m : ℕ) : Polynomial ℝ := (dd_poly k m).choose

lemma Pd_deg (k m : ℕ) : (Pd k m).degree ≤ ((k + m : ℕ) : WithBot ℕ) := (dd_poly k m).choose_spec.1

lemma Pd_eval (k m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : dd x k m = ((Pd k m).eval x : ℝ) :=
  (dd_poly k m).choose_spec.2 x hx

lemma Pd_sum (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (j : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, (Pd p.1 p.2).eval x = if Even j then 1 else 0 := by
  have h := dd_sum x hx j
  simp only [Pd_eval _ _ x hx] at h
  rw [← Complex.ofReal_sum] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

lemma Pd_avg (x y : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) (j : ℕ) :
    (∫ s in (0:ℝ)..(2*Real.pi), uR j (x*y + Real.sqrt (1-x^2) * Real.sqrt (1-y^2) * Real.cos s)) =
      2 * Real.pi * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, (Pd p.1 p.2).eval x * (Pd p.1 p.2).eval y := by
  have h := avg_uR x y hx hy j
  simp only [Pd_eval _ _ x hx, Pd_eval _ _ y hy, ← Complex.ofReal_mul] at h
  rw [← Complex.ofReal_sum] at h
  exact_mod_cast h

noncomputable def Bk (b : ℝ) (k : ℕ) (v : ℝ) : ℝ := 2 * cv b k v / wR (k+1) b

lemma Bk_sum (b : ℝ) (k : ℕ) (v : ℝ) : Bk b k v =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (2 * wR p.2 b / wR (k+1) b) * uR p.1 v := by
  unfold Bk cv
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma Bk_cont (b : ℝ) (k : ℕ) : Continuous (Bk b k) := by
  have : Bk b k = fun v => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (2 * wR p.2 b / wR (k+1) b) * uR p.1 v :=
    funext (Bk_sum b k)
  rw [this]
  exact continuous_finsetSum _ fun p _ => continuous_const.mul (uR_cont _)

noncomputable def cc (b : ℝ) (k : ℕ) (t : Σ _ : ℕ × ℕ, ℕ × ℕ) : ℝ := 2 * wR t.1.2 b / wR (k+1) b
noncomputable def PP (t : Σ _ : ℕ × ℕ, ℕ × ℕ) : Polynomial ℝ := Pd t.2.1 t.2.2
def TT (k : ℕ) : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
  (Finset.HasAntidiagonal.antidiagonal k).sigma fun p => Finset.HasAntidiagonal.antidiagonal p.1

noncomputable def Kk (b : ℝ) (k : ℕ) (x y : ℝ) : ℝ := ∑ t ∈ TT k, cc b k t * ((PP t).eval x * (PP t).eval y)

noncomputable def Dk (b : ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (2 * wR p.2 b / wR (k+1) b) * (if Even p.1 then 1 / ((p.1:ℝ)+1) else 0)

lemma PP_deg (k : ℕ) : ∀ t ∈ TT k, (PP t).degree < ((k+1 : ℕ) : WithBot ℕ) := by
  intro t ht
  unfold TT at ht
  rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.HasAntidiagonal.mem_antidiagonal] at ht
  refine lt_of_le_of_lt (Pd_deg _ _) ?_
  have : t.2.1 + t.2.2 < k + 1 := by omega
  exact_mod_cast this

lemma cc_nonneg (b : ℝ) (hb : 1 < b) (k : ℕ) : ∀ t ∈ TT k, 0 ≤ cc b k t := fun t _ =>
  div_nonneg (mul_nonneg two_pos.le (wR_nonneg' _ b hb)) (wR_nonneg' _ b hb)

lemma K_avg (b : ℝ) (k : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    (∫ s in (0:ℝ)..(2*Real.pi), Bk b k (x*y + Real.sqrt (1-x^2) * Real.sqrt (1-y^2) * Real.cos s)) = 2 * Real.pi * Kk b k x y := by
  simp only [Bk_sum]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro p _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((uR_cont _).comp (by fun_prop))
  simp only [intervalIntegral.integral_const_mul, Pd_avg x y hx hy]
  unfold Kk TT
  rw [Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [cc, PP]
  rw [← Finset.mul_sum]; ring

lemma energy (b : ℝ) (hb : 1 < b) (k : ℕ) (κ : Type) (_ : Fintype κ) (w z : κ → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-1:ℝ) 1) :
    Dk b k * (∑ i, w i)^2 ≤ ∑ t ∈ TT k, cc b k t * (∑ i, w i * (PP t).eval (z i))^2 := by
  unfold Dk TT
  rw [Finset.sum_sigma, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [cc, PP]
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg two_pos.le (wR_nonneg' _ b hb)) (wR_nonneg' _ b hb))
  split_ifs with h
  · have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.HasAntidiagonal.antidiagonal p.1)
      (f := fun q : ℕ × ℕ => ∑ i, w i * (Pd q.1 q.2).eval (z i))
    have h2 : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ i, w i * (Pd q.1 q.2).eval (z i) = ∑ i, w i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Pd_sum _ (hz i), if_pos h, mul_one]
    rw [h2, Finset.Nat.card_antidiagonal] at h1
    have h3 : (0:ℝ) < (p.1:ℝ) + 1 := by positivity
    rw [one_div, inv_mul_le_iff₀ h3]
    exact_mod_cast h1
  · rw [zero_mul]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Dk_int (b : ℝ) (k : ℕ) : ∫ v in (-1:ℝ)..1, Bk b k v = 2 * Dk b k := by
  simp only [Bk_sum]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro p _
    exact (continuous_const.mul (uR_cont _)).intervalIntegrable _ _
  simp only [intervalIntegral.integral_const_mul, uR_int]
  unfold Dk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

lemma wRb_pos (b : ℝ) (hb : 1 < b) (k : ℕ) : 0 < wR (k+1) b :=
  lt_of_lt_of_le (by positivity) (wR_gt k b hb).1

lemma Bk_eq (b : ℝ) (hb : 1 < b) (k : ℕ) (v : ℝ) (hv : v ≤ 1) :
    Bk b k v = (1 - wR (k+1) v / wR (k+1) b) / (b - v) := by
  have h1 := wR_diff b v k
  have h2 := (wRb_pos b hb k).ne'
  have h3 : b - v ≠ 0 := by linarith
  unfold Bk
  rw [div_eq_div_iff h2 h3, sub_mul, div_mul_cancel₀ _ h2]
  linarith

lemma Bk_le (b : ℝ) (hb : 1 < b) (k : ℕ) (v : ℝ) (hv : v ∈ Set.Icc (-1:ℝ) 1) : Bk b k v ≤ 1 / (b - v) := by
  rw [Bk_eq b hb k v hv.2]
  have h1 := div_nonneg (wR_nonneg (k+1) v hv) (wRb_pos b hb k).le
  exact div_le_div_of_nonneg_right (by linarith) (by linarith [hv.2])

lemma Bk_pos (b : ℝ) (hb : 1 < b) (k : ℕ) (hk : 1 ≤ k) (v : ℝ) (hv : v ∈ Set.Icc (-1:ℝ) 1) : 0 < Bk b k v := by
  rw [Bk_eq b hb k v hv.2]
  refine div_pos ?_ (by linarith [hv.2])
  rw [sub_pos, div_lt_one (wRb_pos b hb k)]
  refine lt_of_le_of_lt (wR_le _ v hv) ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  have h := wR_gt j b hb
  rw [show j+1+1 = j+2 by ring]
  push_cast
  nlinarith [h.1, h.2]

lemma vs_mem (x y c : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) (hc : c ∈ Set.Icc (-1:ℝ) 1) :
    x*y + Real.sqrt (1-x^2) * Real.sqrt (1-y^2) * c ∈ Set.Icc (-1:ℝ) 1 := by
  have hA := Real.sq_sqrt (show 0 ≤ 1-x^2 by nlinarith [hx.1, hx.2])
  have hB := Real.sq_sqrt (show 0 ≤ 1-y^2 by nlinarith [hy.1, hy.2])
  have hA0 := Real.sqrt_nonneg (1-x^2)
  have hB0 := Real.sqrt_nonneg (1-y^2)
  set A := Real.sqrt (1-x^2)
  set B := Real.sqrt (1-y^2)
  have h1 : 0 ≤ A * B := mul_nonneg hA0 hB0
  have h2 : A * B * c ≤ A * B := by nlinarith [hc.2]
  have h3 : -(A * B) ≤ A * B * c := by nlinarith [hc.1]
  constructor
  · nlinarith [sq_nonneg (A - B), sq_nonneg (x + y)]
  · nlinarith [sq_nonneg (A - B), sq_nonneg (x - y)]

lemma cos_mem (s : ℝ) : Real.cos s ∈ Set.Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩

lemma K_pos (b : ℝ) (hb : 1 < b) (k : ℕ) (hk : 1 ≤ k) (x y : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    0 < Kk b k x y := by
  have hpi := Real.pi_pos
  have h1 := K_avg b k x y hx hy
  have h2 : 0 < ∫ s in (0:ℝ)..(2*Real.pi), Bk b k (x*y + Real.sqrt (1-x^2) * Real.sqrt (1-y^2) * Real.cos s) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos ?_ (fun s => Bk_pos b hb k hk _ (vs_mem x y _ hx hy (cos_mem s))) (by positivity)
    exact ((Bk_cont b k).comp (by fun_prop)).intervalIntegrable _ _
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

lemma K_le (b : ℝ) (hb : 1 < b) (k : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    Kk b k x y ≤ 1 / Real.sqrt ((b - x*y)^2 - (Real.sqrt (1-x^2) * Real.sqrt (1-y^2))^2) := by
  have hpi := Real.pi_pos
  have h1 := K_avg b k x y hx hy
  set β := Real.sqrt (1-x^2) * Real.sqrt (1-y^2) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hm : ∀ s, x*y + β * Real.cos s ∈ Set.Icc (-1:ℝ) 1 := fun s => vs_mem x y _ hx hy (cos_mem s)
  have h11 := hm 0
  rw [Real.cos_zero, mul_one] at h11
  have h2 := int_cos (b - x*y) β hβ0 (by linarith [h11.2])
  have h3 : (∫ s in (0:ℝ)..(2*Real.pi), Bk b k (x*y + β * Real.cos s)) ≤
      ∫ s in (0:ℝ)..(2*Real.pi), 1 / (b - x*y - β * Real.cos s) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun s _ => ?_
    · exact ((Bk_cont b k).comp (by fun_prop)).intervalIntegrable _ _
    · refine (Continuous.div continuous_const (by fun_prop) fun s => ?_).intervalIntegrable _ _
      have := (hm s).2
      linarith
    · refine (Bk_le b hb k _ (hm s)).trans (le_of_eq ?_)
      congr 1; ring
  rw [h1, h2] at h3
  have h4 : 2 * Real.pi / Real.sqrt ((b - x*y)^2 - β^2) = 2 * Real.pi * (1 / Real.sqrt ((b - x*y)^2 - β^2)) := by ring
  rw [h4] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

lemma mult_ok (k : ℕ) (b : ℝ) (hb : 1 < b)
    (hbC : (1 + b) * (1 + Real.cos (Real.pi / ((k+1 : ℕ):ℝ))) = 4) (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    ∃ p : Polynomial ℝ, p.degree < ((k+1 : ℕ) : WithBot ℕ) ∧ 1 ≤ p.eval x ∧
      ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval y ∧ |x - y| * Kk b k x y ≤ 1 - p.eval y / 2 := by
  have hb1 : (0:ℝ) < 1 + b := by linarith
  set w : ℝ → ℝ := fun v => 1 - 2 * (b - v) / (1 + b) with hw
  set R : ℝ → ℝ := fun v => (b - 1) / (1 + b) * wR (k+1) (w v) with hR
  have hwI : ∀ v ∈ Set.Icc (-1:ℝ) 1, w v ∈ Set.Icc (-1:ℝ) 1 := by
    intro v hv
    have h1 : 0 ≤ 2 * (b - v) / (1 + b) := div_nonneg (by linarith [hv.2]) hb1.le
    have h2 : 2 * (b - v) / (1 + b) ≤ 2 := by rw [div_le_iff₀ hb1]; linarith [hv.1]
    constructor <;> simp only [hw] <;> linarith
  have hR0 : ∀ v ∈ Set.Icc (-1:ℝ) 1, 0 ≤ R v := fun v hv =>
    mul_nonneg (div_nonneg (by linarith) hb1.le) (wR_nonneg _ _ (hwI v hv))
  have hR1 : ∀ v ∈ Set.Icc (-1:ℝ) 1, R v ≤ (b - 1) / (b - v) := by
    intro v hv
    have h1 := wR_mul_le (k+1) _ (hwI v hv)
    have h2 : (0:ℝ) < b - v := by linarith [hv.2]
    have h3 : wR (k+1) (w v) * (1 - w v) = 2 * (wR (k+1) (w v) * (b - v)) / (1 + b) := by
      simp only [hw]; ring
    rw [h3, div_le_iff₀ hb1] at h1
    simp only [hR]
    rw [le_div_iff₀ h2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hb1]
    nlinarith
  have hRone : R 1 = 1 := by
    have h1 : w 1 = Real.cos (Real.pi / ((k+1 : ℕ):ℝ)) := by
      simp only [hw]
      field_simp
      linarith
    have h2 := wR_tR (k+1) (w 1)
    have h3 : tR (k+1) (w 1) = -1 := by
      rw [h1, tR_cos, mul_div_cancel₀ _ (by positivity), Real.cos_pi]
    rw [h3] at h2
    have h4 : 1 - w 1 = 2 * (b - 1) / (1 + b) := by simp only [hw]; ring
    rw [h4] at h2
    simp only [hR]
    have h5 : (b - 1) / (1 + b) * wR (k+1) (w 1) = (wR (k+1) (w 1) * (2 * (b - 1) / (1 + b))) / 2 := by ring
    rw [h5, h2]; norm_num
  obtain ⟨p1, hp1, hp1'⟩ := wR_poly k
  set p0 : Polynomial ℝ := Polynomial.C ((b - 1) / (1 + b)) *
    p1.comp (Polynomial.C (1 - 2 * b / (1 + b)) + Polynomial.C (2 / (1 + b)) * Polynomial.X) with hp0
  have hp0e : ∀ v, p0.eval v = R v := by
    intro v
    simp only [hp0, hR]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hp1']
    congr 2
    simp only [hw]
    simp
    ring
  have hp0d : p0.natDegree ≤ k := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_comp_le.trans ?_
    have : (Polynomial.C (1 - 2 * b / (1 + b)) + Polynomial.C (2 / (1 + b)) * Polynomial.X).natDegree ≤ 1 := by compute_degree
    nlinarith
  obtain ⟨q, hq, hq'⟩ := even_poly x k p0 hp0d
  have hsq : ∀ y ∈ Set.Icc (-1:ℝ) 1, (Real.sqrt (1-x^2) * Real.sqrt (1-y^2))^2 = (1-x^2)*(1-y^2) := by
    intro y hy
    rw [mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2]), Real.sq_sqrt (by nlinarith [hy.1, hy.2])]
  refine ⟨q, ?_, ?_, fun y hy => ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hq) ?_
    exact_mod_cast Nat.lt_succ_self k
  · rw [hq' x (1-x^2) (by ring), hp0e, hp0e, show x*x + (1-x^2) = 1 by ring, hRone]
    have := hR0 (x*x - (1-x^2)) (by constructor <;> nlinarith [hx.1, hx.2])
    linarith
  · have h1 := vs_mem x y 1 hx hy (by constructor <;> norm_num)
    have h2 := vs_mem x y (-1) hx hy (by constructor <;> norm_num)
    have h3 := hsq y hy
    have h4 := K_le b hb k x y hx hy
    set r := Real.sqrt (1-x^2) * Real.sqrt (1-y^2) with hr
    rw [mul_one] at h1
    rw [show x*y + r * (-1) = x*y - r by ring] at h2
    rw [hq' y r h3, hp0e, hp0e]
    refine ⟨add_nonneg (hR0 _ h1) (hR0 _ h2), ?_⟩
    have h5 := hR1 _ h1
    have h6 := hR1 _ h2
    have ha1 : 0 < b - (x*y + r) := by linarith [h1.2]
    have ha2 : 0 < b - (x*y - r) := by linarith [h2.2]
    have h7 : (b - x*y)^2 - r^2 = (b - (x*y + r)) * (b - (x*y - r)) := by ring
    rw [h7] at h4
    have h8 : (1 - (x*y + r)) * (1 - (x*y - r)) = (x - y)^2 := by linear_combination -h3
    set a1 := b - (x*y + r) with ha1d
    set a2 := b - (x*y - r) with ha2d
    have hs : 0 < Real.sqrt (a1 * a2) := Real.sqrt_pos.2 (mul_pos ha1 ha2)
    have hs2 : Real.sqrt (a1 * a2)^2 = a1 * a2 := Real.sq_sqrt (mul_pos ha1 ha2).le
    have h9 : |x - y| * Kk b k x y ≤ |x - y| / Real.sqrt (a1 * a2) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    set m1 := 1 - (b - 1) / a1 with hm1
    set m2 := 1 - (b - 1) / a2 with hm2
    have hm1' : m1 = (1 - (x*y + r)) / a1 := by
      rw [hm1, eq_div_iff ha1.ne', sub_mul, div_mul_cancel₀ _ ha1.ne', ha1d]; ring
    have hm2' : m2 = (1 - (x*y - r)) / a2 := by
      rw [hm2, eq_div_iff ha2.ne', sub_mul, div_mul_cancel₀ _ ha2.ne', ha2d]; ring
    have hm10 : 0 ≤ m1 := by rw [hm1']; exact div_nonneg (by linarith [h1.2]) ha1.le
    have hm20 : 0 ≤ m2 := by rw [hm2']; exact div_nonneg (by linarith [h2.2]) ha2.le
    have h10 : (|x - y| / Real.sqrt (a1 * a2))^2 = m1 * m2 := by
      rw [div_pow, sq_abs, hs2, hm1', hm2', div_mul_div_comm, h8]
    have h11 : |x - y| / Real.sqrt (a1 * a2) ≤ (m1 + m2) / 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg (m1 - m2)]
    linarith

lemma int_inv (b s t : ℝ) (hst : s ≤ t) (ht : t < b) :
    ∫ v in s..t, 1 / (b - v) = Real.log (b - s) - Real.log (b - t) := by
  have h : ∀ v ∈ Set.uIcc s t, HasDerivAt (fun v => -Real.log (b - v)) (1 / (b - v)) v := by
    intro v hv
    rw [Set.uIcc_of_le hst] at hv
    have h1 : b - v ≠ 0 := by linarith [hv.2]
    refine ((((hasDerivAt_id' v).const_sub b).log h1).neg).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun v hv => ?_
    rw [Set.uIcc_of_le hst] at hv
    linarith [hv.2]

lemma wR_cont (k : ℕ) : Continuous (wR (k+1)) := by
  obtain ⟨p, _, hp⟩ := wR_poly k
  have : wR (k+1) = fun v => p.eval v := funext fun v => (hp v).symm
  rw [this]; exact p.continuous

lemma int_W (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : 1 < b) (n p : ℝ) (hn : n = ((k+1:ℕ):ℝ)) (hp : p = 2 / n^2) :
    ∫ v in (-1:ℝ)..1, wR (k+1) v / (b - v) ≤
      n^2 * (Real.log (b - 1 + p) - Real.log (b - 1)) + 2 / (b - 1) * (Real.log (b - 1 + p) - Real.log p) := by
  have hn2 : 2 ≤ n := by rw [hn]; exact_mod_cast (by omega : 2 ≤ k + 1)
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp2 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; nlinarith
  have hint : ∀ s t : ℝ, s ≤ t → t ≤ 1 → IntervalIntegrable (fun v => wR (k+1) v / (b - v)) MeasureTheory.volume s t := by
    intro s t hst ht
    refine ContinuousOn.intervalIntegrable ?_
    refine (wR_cont k).continuousOn.div (by fun_prop) fun v hv => ?_
    rw [Set.uIcc_of_le hst] at hv
    linarith [hv.2]
  have hint1 : ∀ c s t : ℝ, s ≤ t → t < c → IntervalIntegrable (fun v => 1 / (c - v)) MeasureTheory.volume s t := by
    intro c s t hst ht
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun v hv => ?_
    rw [Set.uIcc_of_le hst] at hv
    linarith [hv.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) (1-p) (by linarith) (by linarith)) (hint (1-p) 1 (by linarith) le_rfl)]
  have h1 : ∫ v in (1-p)..1, wR (k+1) v / (b - v) ≤ n^2 * (Real.log (b - 1 + p) - Real.log (b - 1)) := by
    have h2 := int_inv b (1-p) 1 (by linarith) hb
    rw [show b - (1-p) = b - 1 + p by ring] at h2
    rw [← h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (hint _ _ (by linarith) le_rfl) ((hint1 b _ _ (by linarith) hb).const_mul _) fun v hv => ?_
    have h3 := wR_le (k+1) v ⟨by linarith [hv.1], hv.2⟩
    rw [← hn] at h3
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h3 (by linarith [hv.2])
  have h2 : ∫ v in (-1:ℝ)..(1-p), wR (k+1) v / (b - v) ≤ 2 / (b - 1) * (Real.log (b - 1 + p) - Real.log p) := by
    have h3 := int_inv b (-1) (1-p) (by linarith) (by linarith)
    have h4 := int_inv 1 (-1) (1-p) (by linarith) (by linarith)
    have h5 : ∫ v in (-1:ℝ)..(1-p), 2 / (b - 1) * (1 / (1 - v) - 1 / (b - v)) =
        2 / (b - 1) * ((Real.log (1 - -1) - Real.log (1 - (1-p))) - (Real.log (b - -1) - Real.log (b - (1-p)))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hint1 1 _ _ (by linarith) (by linarith))
        (hint1 b _ _ (by linarith) (by linarith)), h3, h4]
    have h6 : ∫ v in (-1:ℝ)..(1-p), wR (k+1) v / (b - v) ≤ ∫ v in (-1:ℝ)..(1-p), 2 / (b - 1) * (1 / (1 - v) - 1 / (b - v)) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint _ _ (by linarith) (by linarith))
        (((hint1 1 _ _ (by linarith) (by linarith)).sub (hint1 b _ _ (by linarith) (by linarith))).const_mul _) fun v hv => ?_
      have h7 := wR_mul_le (k+1) v ⟨hv.1, by linarith [hv.2]⟩
      have h8 : 0 < 1 - v := by linarith [hv.2]
      have h9 : 0 < b - v := by linarith
      have h10 : b - 1 ≠ 0 := by linarith
      have h11 : 2 / (b - 1) * (1 / (1 - v) - 1 / (b - v)) = 2 / (1 - v) / (b - v) := by
        field_simp; ring
      rw [h11]
      refine div_le_div_of_nonneg_right ?_ h9.le
      rwa [le_div_iff₀ h8]
    refine h6.trans ?_
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg two_pos.le (by linarith))
    have h12 : Real.log (1 - -1) ≤ Real.log (b - -1) := Real.log_le_log (by norm_num) (by linarith)
    rw [show b - (1-p) = b - 1 + p by ring, show 1 - (1-p) = p by ring]
    linarith
  linarith

lemma Dk_lower (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : 1 < b) :
    (Real.log 2 - Real.log (b - 1)) / 2 - (1 + Real.log (1 + (b - 1) * ((k+1:ℕ):ℝ)^2 / 2)) / (tR (k+1) b - 1) ≤ Dk b k := by
  set n : ℝ := ((k+1:ℕ):ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; positivity
  have he : 0 < b - 1 := by linarith
  have hW := wRb_pos b hb k
  set W := wR (k+1) b with hWd
  have hT : tR (k+1) b - 1 = W * (b - 1) := by have := wR_tR (k+1) b; linarith
  have hT0 : 0 < tR (k+1) b - 1 := by rw [hT]; positivity
  have h1 := Dk_int b k
  have h2 := int_W k hk b hb n (2 / n^2) hn rfl
  have hi1 : IntervalIntegrable (fun v => 1 / (b - v)) MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hv
    linarith [hv.2]
  have hi2 : IntervalIntegrable (fun v => wR (k+1) v / (b - v)) MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (wR_cont k).continuousOn.div (by fun_prop) fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hv
    linarith [hv.2]
  have h3 : ∫ v in (-1:ℝ)..1, Bk b k v = (Real.log (b - -1) - Real.log (b - 1)) - 1 / W * ∫ v in (-1:ℝ)..1, wR (k+1) v / (b - v) := by
    rw [← int_inv b (-1) 1 (by norm_num) hb, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 (hi2.const_mul _)]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hv
    rw [Bk_eq b hb k v hv.2]; ring
  have h4 : Real.log 2 ≤ Real.log (b - -1) := Real.log_le_log (by norm_num) (by linarith)
  set p : ℝ := 2 / n^2 with hp
  have hp0 : 0 < p := by positivity
  have h5 : Real.log (b - 1 + p) - Real.log (b - 1) ≤ p / (b - 1) := by
    rw [← Real.log_div (by positivity) he.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have h6 : Real.log (b - 1 + p) - Real.log p = Real.log (1 + (b - 1) * n^2 / 2) := by
    rw [← Real.log_div (by positivity) hp0.ne']
    congr 1
    rw [hp]; field_simp; ring
  rw [h6] at h2
  set Lg := Real.log (1 + (b - 1) * n^2 / 2)
  have h7 : 1 / W * ∫ v in (-1:ℝ)..1, wR (k+1) v / (b - v) ≤ 2 * ((1 + Lg) / (tR (k+1) b - 1)) := by
    have h8 : n^2 * (Real.log (b - 1 + p) - Real.log (b - 1)) ≤ n^2 * (p / (b - 1)) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h9 : n^2 * (p / (b - 1)) = 2 / (b - 1) := by rw [hp]; field_simp
    have h10 : 2 * ((1 + Lg) / (tR (k+1) b - 1)) = 1 / W * (2 / (b - 1) + 2 / (b - 1) * Lg) := by
      rw [hT]; field_simp
    rw [h10]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [h3] at h1
  linarith

lemma sinh_ev : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → Real.sinh (1.55/(n:ℝ)) ≤ 1.01 * (1.55/(n:ℝ)) := by
  have h : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  have h2 := h.isLittleO.def (c := 0.01) (by norm_num)
  have h3 : Filter.Tendsto (fun n : ℕ => (1.55:ℝ)/(n:ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1.55
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h3.eventually h2)
  refine ⟨N+2, by omega, fun n hn => ?_⟩
  have h5 := hN n (by omega)
  have h0 : 0 ≤ (1.55:ℝ)/(n:ℝ) := by positivity
  simp only [Real.sinh_zero, sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg h0] at h5
  linarith [(abs_le.1 h5).2]

lemma D_bound : ∃ N : ℕ, 2 ≤ N ∧ ∀ k : ℕ, N ≤ k + 1 → ∃ b : ℝ, 1 < b ∧
    (1 + b) * (1 + Real.cos (Real.pi / ((k+1 : ℕ):ℝ))) = 4 ∧ Real.log ((k+1:ℕ):ℝ) - 0.68 ≤ Dk b k := by
  obtain ⟨N1, hN1, h1⟩ := tan_ev
  obtain ⟨N2, hN2, h2⟩ := sinh_ev
  refine ⟨N1 + N2, by omega, fun k hk => ?_⟩
  obtain ⟨h3, h4⟩ := h1 (k+1) (by omega)
  have h5 := h2 (k+1) (by omega)
  have hk1 : 1 ≤ k := by omega
  have hpi := Real.pi_gt_d4
  set n : ℝ := ((k+1:ℕ):ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; positivity
  set φ := Real.pi / (2 * n) with hφ
  have hφ0 : 0 < φ := by positivity
  have hφ1 : φ < Real.pi / 2 := by linarith
  have ht1 : φ < Real.tan φ := Real.lt_tan hφ0 hφ1
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  set t := Real.tan φ with ht
  have ht0 : 0 < t := hφ0.trans ht1
  have htc : t * Real.cos φ = Real.sin φ := Real.tan_mul_cos hc.ne'
  have hsc := Real.sin_sq_add_cos_sq φ
  have htc2 : (1 + t^2) * Real.cos φ^2 = 1 := by rw [← htc] at hsc; linear_combination hsc
  refine ⟨1 + 2 * t^2, by nlinarith, ?_, ?_⟩
  · have : Real.pi / n = 2 * φ := by rw [hφ]; field_simp
    rw [this, Real.cos_two_mul]
    linear_combination 4 * htc2
  · have hb : (1:ℝ) < 1 + 2 * t^2 := by nlinarith
    refine le_trans ?_ (Dk_lower k hk1 _ hb)
    rw [← hn]
    have hT : 11.09 ≤ tR (k+1) (1 + 2 * t^2) := by
      refine cosh31.trans ?_
      rw [← Real.cosh_arcosh hb.le, tR_cosh, ← hn]
      set θ := Real.arcosh (1 + 2 * t^2) with hθ
      have hθ0 : 0 ≤ θ := Real.arcosh_nonneg hb.le
      have h6 : Real.cosh (3.1 / n) ≤ Real.cosh θ := by
        rw [Real.cosh_arcosh hb.le]
        have h7 : (3.1:ℝ) / n = 2 * (1.55 / n) := by ring
        rw [h7, Real.cosh_two_mul, Real.cosh_sq]
        have h8 : 0 ≤ Real.sinh (1.55 / n) := Real.sinh_nonneg_iff.2 (by positivity)
        have h9 : Real.sinh (1.55 / n) ≤ t := by
          refine h5.trans (le_trans ?_ ht1.le)
          rw [hφ, ← mul_div_assoc, div_le_div_iff₀ hn0 (by positivity)]
          nlinarith
        nlinarith
      have h10 : 3.1 / n ≤ θ := by
        have := Real.cosh_le_cosh.1 h6
        rwa [abs_of_nonneg (by positivity), abs_of_nonneg hθ0] at this
      rw [Real.cosh_le_cosh, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ hn0] at h10
      linarith
    have hl1 : (Real.log 2 - Real.log (1 + 2 * t^2 - 1)) / 2 = - Real.log t := by
      rw [show 1 + 2 * t^2 - 1 = 2 * t^2 by ring, Real.log_mul two_ne_zero (by positivity), Real.log_pow]
      push_cast; ring
    have hl2 : Real.log t ≤ 0.455 - Real.log n := by
      have h6 : 1.001 * φ = 1.001 * (Real.pi / 2) / n := by rw [hφ]; field_simp
      have h7 := Real.log_le_log ht0 h3
      rw [h6, Real.log_div (by positivity) hn0.ne'] at h7
      linarith [logs.1]
    have htn : t * n ≤ 1.001 * (Real.pi / 2) := by
      have h6 : 1.001 * (Real.pi / 2) = 1.001 * φ * n := by rw [hφ]; field_simp
      rw [h6]; exact mul_le_mul_of_nonneg_right h3 hn0.le
    have hl3 : Real.log (1 + (1 + 2 * t^2 - 1) * n^2 / 2) ≤ 1.25 := by
      refine le_trans (Real.log_le_log (by nlinarith [sq_nonneg (t*n)]) ?_) logs.2
      have := pow_le_pow_left₀ (by positivity) htn 2
      nlinarith
    rw [hl1]
    have hl4 : (1 + Real.log (1 + (1 + 2 * t^2 - 1) * n^2 / 2)) / (tR (k+1) (1 + 2 * t^2) - 1) ≤ 0.225 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

end Prove2MeLebesgueLengths.Proof_uniform_eventual_bound

open Prove2MeLebesgueLengths.Proof_uniform_eventual_bound

theorem Prove2MeLebesgueLengths.uniform_eventual_bound (d : ℝ)
    (hd : 0 < d) (hd' : d < Real.eulerMascheroniConstant - 1 / 2) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ X : Fin n → ℝ, IsRow X →
      ∀ u : ℝ, 0 < u →
        2 - Real.pi * u / (Real.log (n : ℝ) + d) ≤ superlevelLength X u := by
  obtain ⟨N1, hN1, h1⟩ := D_bound
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (hlog.eventually_ge_atTop 10)
  refine ⟨N1 + N2, by omega, fun n hn X hX u hu => ?_⟩
  have h10 := hN2 n (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, hb, hbC, hD⟩ := h1 k (by omega)
  have hk : 1 ≤ k := by omega
  have hD0 : 0 < Dk b k := by linarith
  have hmain := final_length (TT k) (cc b k) PP (cc_nonneg b hb k) (k+1) (by omega) (PP_deg k) (Dk b k) hD0
    (fun κ i w z hz => energy b hb k κ i w z hz) (fun x hx y hy => K_pos b hb k hk x y hx hy)
    (fun x hx => mult_ok k b hb hbC x hx) X hX u
  have hg := gamma_lt
  have hpi := Real.pi_gt_d4
  set l := Real.log ((k+1:ℕ):ℝ) + d with hl
  have hl0 : 0 < l := by linarith
  have hsl : 0 ≤ superlevelLength X u := ENNReal.toReal_nonneg
  rcases le_or_gt (2 * l) (Real.pi * u) with h | h
  · have : 2 ≤ Real.pi * u / l := by rw [le_div_iff₀ hl0]; exact h
    linarith
  · refine le_trans ?_ hmain
    have h2 : Real.pi * max (u - 1/2) 0 / Dk b k ≤ Real.pi * u / l := by
      rcases le_or_gt u (1/2) with hu2 | hu2
      · rw [max_eq_right (by linarith)]; simp; positivity
      · rw [max_eq_left (by linarith), div_le_div_iff₀ hD0 hl0]
        have h3 : l - Dk b k ≤ 0.774 := by linarith
        have h4 : u * (l - Dk b k) ≤ u * 0.774 := mul_le_mul_of_nonneg_left h3 hu.le
        have h5 : u * 0.774 ≤ l / 2 := by nlinarith
        have h6 : (u - 1/2) * l ≤ u * Dk b k := by linarith
        have h7 := mul_le_mul_of_nonneg_left h6 Real.pi_pos.le
        linarith
    linarith
