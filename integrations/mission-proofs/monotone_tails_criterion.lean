-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosContractedZeros.Proof_monotone_tails_criterion.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosContractedZeros

open Prove2MeErdosContractedZeros

namespace Prove2MeErdosContractedZeros.Proof_monotone_tails_criterion

theorem A_Tbound (d : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    (Polynomial.Chebyshev.T ℝ d).eval y ≤ (y + √(y^2-1))^d := by
  have h1 : Real.cosh (Real.arcosh y) = y := Real.cosh_arcosh hy
  have h0 : 0 ≤ Real.arcosh y := Real.arcosh_nonneg hy
  have h2 : √(y^2-1) = Real.sinh (Real.arcosh y) := by
    rw [← h1, Real.arcosh_cosh h0, ← Real.sinh_sq, Real.sqrt_sq (Real.sinh_nonneg_iff.2 h0)]
  rw [h2]
  nth_rw 1 2 [← h1]
  rw [Polynomial.Chebyshev.T_real_cosh, Real.cosh_add_sinh, ← Real.exp_nat_mul, Real.cosh_eq]
  have : Real.exp (-(((d:ℤ):ℝ) * Real.arcosh y)) ≤ Real.exp (((d:ℤ):ℝ) * Real.arcosh y) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ ((d:ℤ):ℝ) * Real.arcosh y := by positivity
    linarith
  push_cast at *
  linarith

theorem A_mono (y z : ℝ) (hy : 1 ≤ y) (h : y ≤ z) : y + √(y^2-1) ≤ z + √(z^2-1) := by
  have : √(y^2-1) ≤ √(z^2-1) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

theorem A_growth_pos (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (K : ℝ) (hK : 0 < K)
    (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ K) (x : ℝ) (hx : 1 ≤ x) :
    |p.eval x| ≤ K * (x + √(x^2-1))^d := by
  have key : ∀ q : Polynomial ℝ, q.natDegree ≤ d → (∀ x ∈ Set.Icc (-1:ℝ) 1, |q.eval x| ≤ K) →
      q.eval x ≤ K * (x + √(x^2-1))^d := by
    intro q hq hb
    have := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := d)
      (P := Polynomial.C K⁻¹ * q) (k := 0) hx
      (Polynomial.natDegree_le_iff_degree_le.1 ((Polynomial.natDegree_C_mul_le _ _).trans hq)) (by
        intro y hy
        have := hb y hy
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.2 hK)]
        rw [inv_mul_le_iff₀ hK]; linarith)
    simp only [Function.iterate_zero, id, Polynomial.eval_mul, Polynomial.eval_C] at this
    rw [inv_mul_le_iff₀ hK] at this
    exact this.trans (mul_le_mul_of_nonneg_left (A_Tbound d x hx) hK.le)
  rw [abs_le]
  constructor
  · have := key (-p) (by simpa using hp) (by simpa using h)
    rw [Polynomial.eval_neg] at this; linarith
  · exact key p hp h

theorem A_comp_deg (p : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d) (a b : ℝ) :
    (p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree ≤ d := by
  refine Polynomial.natDegree_comp_le.trans ?_
  calc _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ (Polynomial.natDegree_linear_le)
    _ ≤ d := by omega

theorem A_growth (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (K : ℝ) (hK : 0 < K)
    (a b : ℝ) (hab : a < b)
    (h : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ K) (e : ℝ) (he : 0 ≤ e) (x : ℝ)
    (hx : |2 * x - a - b| ≤ (1+e) * (b-a)) :
    |p.eval x| ≤ K * (1 + e + √((1+e)^2-1))^d := by
  have hL : 0 < b - a := by linarith
  have hone : 1 ≤ 1 + e + √((1+e)^2-1) := by have := Real.sqrt_nonneg ((1+e)^2-1); linarith
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → 1 ≤ s * ((2*x-a-b)/(b-a)) → |p.eval x| ≤ K * (1 + e + √((1+e)^2-1))^d := by
    intro s hs h1
    have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have := A_growth_pos d (p.comp (Polynomial.C (s*(b-a)/2) * Polynomial.X + Polynomial.C ((a+b)/2)))
      (A_comp_deg p d hp _ _) K hK (by
        intro y hy
        rw [Polynomial.eval_comp]
        apply h
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        obtain ⟨h1, h2⟩ := hy
        rcases hs with h | h <;> rw [h] <;> constructor <;> nlinarith) (s * ((2*x-a-b)/(b-a))) h1
    have e1 : Polynomial.eval (s * ((2*x-a-b)/(b-a))) (p.comp (Polynomial.C (s*(b-a)/2) * Polynomial.X + Polynomial.C ((a+b)/2))) = p.eval x := by
      rw [Polynomial.eval_comp]
      congr 1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have : s * (b - a) / 2 * (s * ((2 * x - a - b) / (b - a))) = (s*s) * (2*x-a-b)/2 := by
        field_simp
      rw [this, hss]; ring
    rw [e1] at this
    refine this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hK.le)
    apply A_mono _ _ h1
    have : |(2*x-a-b)/(b-a)| ≤ 1 + e := by
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; exact hx
    have := abs_le.1 this
    rcases hs with h | h <;> rw [h] <;> linarith
  by_cases h1 : 1 ≤ (2*x-a-b)/(b-a)
  · exact key 1 (Or.inl rfl) (by linarith)
  by_cases h2 : (2*x-a-b)/(b-a) ≤ -1
  · exact key (-1) (Or.inr rfl) (by linarith)
  push Not at h1 h2
  rw [div_lt_iff₀ hL] at h1
  rw [lt_div_iff₀ hL] at h2
  refine (h x ⟨by linarith, by linarith⟩).trans ?_
  have := one_le_pow₀ hone (n := d)
  nlinarith

theorem A_monic_low (d : ℕ) (p : Polynomial ℝ) (hp : p.Monic) (hd : p.natDegree = d) (K : ℝ) (hK : 0 < K)
    (a b : ℝ) (hab : a < b) (h : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ K) : ((b-a)/4)^d ≤ K := by
  have hL : 0 < b - a := by linarith
  have hne : (b-a)/2 ≠ 0 := by positivity
  set q := Polynomial.C ((b-a)/2) * Polynomial.X + Polynomial.C ((a+b)/2) with hq
  have hqd : q.natDegree = 1 := Polynomial.natDegree_linear hne
  have := Polynomial.Chebyshev.leadingCoeff_le_of_forall_abs_le_one (n := d)
      (P := Polynomial.C K⁻¹ * p.comp q)
      (Polynomial.natDegree_le_iff_degree_le.1 ((Polynomial.natDegree_C_mul_le _ _).trans (A_comp_deg p d hd.le _ _))) (by
        intro y hy
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.2 hK)]
        rw [inv_mul_le_iff₀ hK, Polynomial.eval_comp, mul_one]
        apply h
        simp only [hq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        obtain ⟨h1, h2⟩ := hy
        constructor <;> nlinarith)
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_comp (by omega), hp.leadingCoeff,
    hq, Polynomial.leadingCoeff_linear hne, hd, inv_mul_le_iff₀ hK, one_mul] at this
  have h2 : (2:ℝ)^(d-1) ≤ 2^d := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : ((b-a)/2)^d = ((b-a)/4)^d * 2^d := by rw [← mul_pow]; congr 1; ring
  rw [h3] at this
  have h4 : (0:ℝ) < 2^d := by positivity
  nlinarith

theorem A_cheb (d : ℕ) (a b : ℝ) (hab : a < b) : ∃ p : Polynomial ℝ, p.Monic ∧ p.natDegree = d ∧
    ∀ x ∈ Set.Icc a b, |p.eval x| ≤ 2 * ((b-a)/4)^d := by
  have hL : 0 < b - a := by linarith
  have hne : 2/(b-a) ≠ 0 := by positivity
  set q := Polynomial.C (2/(b-a)) * Polynomial.X + Polynomial.C (-(a+b)/(b-a)) with hq
  have hqd : q.natDegree = 1 := Polynomial.natDegree_linear hne
  set r := (Polynomial.Chebyshev.T ℝ d).comp q with hr
  have hrd : r.natDegree = d := by
    rw [hr, Polynomial.natDegree_comp, hqd, Polynomial.Chebyshev.natDegree_T]; simp
  have hrl : r.leadingCoeff = 2^(d-1) * (2/(b-a))^d := by
    rw [hr, Polynomial.leadingCoeff_comp (by omega), Polynomial.Chebyshev.leadingCoeff_T, Polynomial.Chebyshev.natDegree_T,
      hq, Polynomial.leadingCoeff_linear hne]; simp
  have hpos : 0 < r.leadingCoeff := by rw [hrl]; positivity
  refine ⟨Polynomial.C r.leadingCoeff⁻¹ * r, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hpos.ne']
  · rw [Polynomial.natDegree_C_mul (inv_ne_zero hpos.ne'), hrd]
  · intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos]
    have h1 : |r.eval x| ≤ 1 := by
      rw [hr, Polynomial.eval_comp]
      apply Polynomial.Chebyshev.abs_eval_T_real_le_one
      simp only [hq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have : 2/(b-a)*x + -(a+b)/(b-a) = (2*x-a-b)/(b-a) := by ring
      rw [this, abs_div, abs_of_pos hL, div_le_one hL, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    refine h1.trans ?_
    rw [hrl]
    have : 2 ^ (d - 1) * (2 / (b - a)) ^ d * (2 * ((b - a) / 4) ^ d) = 2^(d-1) * 2 * (1/2)^d := by
      have : (2 / (b - a)) ^ d * ((b - a) / 4) ^ d = (1/2)^d := by
        rw [← mul_pow]; congr 1; field_simp; norm_num
      rw [← this]; ring
    rw [this]
    rcases d with _ | d
    · norm_num
    · simp only [Nat.add_sub_cancel]
      rw [← pow_succ, ← mul_pow]; norm_num

theorem B_deriv (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (K : ℝ) (hK : 0 < K)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (c L : ℝ) (hL : 0 < L)
    (h : ∀ t ∈ Set.Icc (0:ℝ) L, |p.eval (c + s * t)| ≤ K) (t : ℝ) (ht : L / 4 ≤ t) (ht2 : t ≤ L) :
    |s * p.derivative.eval (c + s * t)| ≤ 8 * (d+1)^2 / L * K := by
  have ht0 : 0 < t := by linarith
  have key : ∀ q : Polynomial ℝ, q.natDegree ≤ d → (∀ t ∈ Set.Icc (0:ℝ) L, |q.eval (c + s * t)| ≤ K) →
      s * q.derivative.eval (c + s * t) ≤ 8 * (d+1)^2 / L * K := by
    intro q hq hb
    have := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := d)
      (P := Polynomial.C K⁻¹ * q.comp (Polynomial.C (s*t/2) * Polynomial.X + Polynomial.C (c+s*t/2))) (k := 1) (le_refl (1:ℝ))
      (Polynomial.natDegree_le_iff_degree_le.1 ((Polynomial.natDegree_C_mul_le _ _).trans (A_comp_deg q d hq _ _))) (by
        intro y hy
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.2 hK)]
        rw [inv_mul_le_iff₀ hK, Polynomial.eval_comp, mul_one]
        have := hb (t*(1+y)/2) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
        have e : Polynomial.eval y (Polynomial.C (s*t/2) * Polynomial.X + Polynomial.C (c+s*t/2)) = c + s * (t*(1+y)/2) := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          ring
        rw [e]; exact this)
    simp only [Function.iterate_one, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.derivative_add, Polynomial.derivative_X, mul_one, add_zero, Polynomial.Chebyshev.derivative_T_eval_one] at this
    have e : s * t / 2 + (c + s*t/2) = c + s * t := by ring
    rw [e, inv_mul_le_iff₀ hK] at this
    have hq2 : (((d:ℤ):ℝ))^2 ≤ (d+1)^2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have h3 : s * q.derivative.eval (c + s * t) ≤ 2/t * (K * (d+1)^2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht0]
      push_cast at this hq2
      nlinarith
    refine h3.trans ?_
    have : 2/t ≤ 8/L := by rw [div_le_div_iff₀ ht0 hL]; linarith
    calc 2/t * (K * (d+1)^2) ≤ 8/L * (K * (d+1)^2) := by gcongr
      _ = _ := by ring
  rw [abs_le]
  constructor
  · have := key (-p) (by simpa using hp) (by simpa using h)
    simp only [Polynomial.derivative_neg, Polynomial.eval_neg] at this; linarith
  · exact key p hp h

theorem B_nik (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (a b : ℝ) (hab : a < b) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    (p.eval x)^2 ≤ 128 * (d+1)^2 / (b-a) * ∫ y in a..b, (p.eval y)^2 := by
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab.le)
    (f := fun x => |p.eval x|) (p.continuous.abs.continuousOn)
  have hmax' : ∀ y ∈ Set.Icc a b, |p.eval y| ≤ |p.eval x0| := fun y hy => hmax hy
  set K := |p.eval x0| with hKdef
  have hxK := hmax' x hx
  have hLL : 0 < b - a := by linarith
  have hint0 : 0 ≤ ∫ y in a..b, (p.eval y)^2 := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  by_cases hK0 : K = 0
  · have : p.eval x = 0 := by rw [hK0] at hxK; exact abs_nonpos_iff.1 hxK
    rw [this, zero_pow two_ne_zero]
    exact mul_nonneg (div_nonneg (by positivity) hLL.le) hint0
  have hK : 0 < K := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hK0)
  have hx2 : (p.eval x)^2 ≤ K^2 := by rw [← sq_abs]; gcongr
  refine hx2.trans ?_
  -- choose side
  obtain ⟨s, hs, c, L, hL, hL2, hx0c, hsub⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ c L : ℝ, 0 < L ∧ (b-a)/2 ≤ L ∧ x0 = c + s * L ∧
      ∀ t ∈ Set.Icc (0:ℝ) L, c + s * t ∈ Set.Icc a b := by
    obtain ⟨h1, h2⟩ := hx0
    by_cases hm : (a+b)/2 ≤ x0
    · refine ⟨1, Or.inl rfl, a, x0 - a, by linarith, by linarith, by ring, ?_⟩
      intro t ht; constructor <;> linarith [ht.1, ht.2]
    · refine ⟨-1, Or.inr rfl, b, b - x0, by linarith, by linarith, by ring, ?_⟩
      intro t ht; constructor <;> linarith [ht.1, ht.2]
  set D : ℝ := (d+1)^2 with hD
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  set δ := L / (16 * D) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδL : δ ≤ L / 16 := by rw [hδ]; gcongr; linarith
  have hder := B_deriv d p hp K hK s hs c L hL (fun t ht => hmax' _ (hsub t ht))
  have hss : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> simp
  have hlow : ∀ t ∈ Set.Icc (L - δ) L, K/2 ≤ |p.eval (c + s * t)| := by
    intro t ht
    have := (convex_Icc (L-δ) L).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => p.eval (c + s*t))
      (f' := fun t => s * p.derivative.eval (c + s*t)) (C := 8 * (d+1)^2 / L * K) (x := t) (y := L) (by
        intro u hu
        have h1 : HasDerivAt (fun t => c + s * t) s u := by
          simpa using ((hasDerivAt_id u).const_mul s).const_add c
        have h2 := (p.hasDerivAt (c + s*u)).comp u h1
        rw [mul_comm] at h2
        exact h2.hasDerivWithinAt) (by
        intro u hu
        exact hder u (by linarith [hu.1]) hu.2) ht ⟨by linarith, le_refl _⟩
    simp only [Real.norm_eq_abs] at this
    rw [← hx0c] at this
    have h3 : 8 * (d+1)^2 / L * K * |L - t| ≤ K/2 := by
      rw [abs_of_nonneg (by linarith [ht.2])]
      calc 8 * (d+1)^2 / L * K * (L - t) ≤ 8 * (d+1)^2 / L * K * δ := by
            gcongr; linarith [ht.1]
        _ = K/2 := by rw [hδ, ← hD]; field_simp; norm_num
    have h4 : |p.eval x0| - |p.eval (c+s*t)| ≤ |p.eval x0 - p.eval (c+s*t)| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hI : K^2/4 * δ ≤ ∫ y in a..b, (p.eval y)^2 := by
    obtain ⟨α, β, h1, h2, h3, h4⟩ : ∃ α β : ℝ, β - α = δ ∧ a ≤ α ∧ β ≤ b ∧ ∀ y ∈ Set.Icc α β, K/2 ≤ |p.eval y| := by
      have m1 := hsub (L-δ) ⟨by linarith, by linarith⟩
      have m2 := hsub L ⟨by linarith, by linarith⟩
      rcases hs with h | h
      · refine ⟨c + s*(L-δ), c+s*L, by rw [h]; ring, m1.1, m2.2, ?_⟩
        intro y hy
        have := hlow (y - c) (by rw [h] at hy; constructor <;> linarith [hy.1, hy.2])
        rw [h] at this; convert this using 3; ring
      · refine ⟨c + s*L, c+s*(L-δ), by rw [h]; ring, m2.1, m1.2, ?_⟩
        intro y hy
        have := hlow (c - y) (by rw [h] at hy; constructor <;> linarith [hy.1, hy.2])
        rw [h] at this; convert this using 3; ring
    have hci : ∀ u v, IntervalIntegrable (fun y => (p.eval y)^2) MeasureTheory.volume u v :=
      fun u v => (p.continuous.pow 2).intervalIntegrable u v
    calc K^2/4 * δ = ∫ y in α..β, K^2/4 := by rw [intervalIntegral.integral_const, h1]; simp; ring
      _ ≤ ∫ y in α..β, (p.eval y)^2 := by
        apply intervalIntegral.integral_mono_on (by linarith) (by simp) (hci _ _)
        intro y hy
        have := h4 y hy
        rw [← sq_abs (p.eval y)]
        nlinarith
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_interval h2 (by linarith) h3 _ (hci _ _)
        exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  have h5 : K^2 = 64 * D / L * (K^2/4*δ) := by rw [hδ]; field_simp; norm_num
  rw [h5]
  have h6 : 64 * D / L ≤ 128 * D/(b-a) := by
    rw [div_le_div_iff₀ hL hLL]; nlinarith
  exact mul_le_mul h6 hI (by positivity) (by positivity)

noncomputable def Cint (w : ℝ → ℝ) (p : Polynomial ℝ) : ℝ := ∫ x, p.eval x * w x

noncomputable def Cv (p : Polynomial ℝ) : ℝ := sSup {x : ℝ | x ∈ p.roots}

theorem C_meas (w : ℝ → ℝ) (hw : IsWeight w) : MeasureTheory.AEStronglyMeasurable w MeasureTheory.volume := by
  have := (hw.2 0).aestronglyMeasurable
  simpa using this

theorem C_integrable (w : ℝ → ℝ) (hw : IsWeight w) (p : Polynomial ℝ) :
    MeasureTheory.Integrable (fun x => p.eval x * w x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [add_mul]
  | monomial m c =>
    have h1 : MeasureTheory.Integrable (fun x : ℝ => x^m * w x) := by
      refine (hw.2 m).mono ((continuous_pow m).aestronglyMeasurable.mul (C_meas w hw)) (Filter.Eventually.of_forall fun x => ?_)
      simp
    refine (h1.const_mul c).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_assoc]

theorem C_add (w : ℝ → ℝ) (hw : IsWeight w) (p q : Polynomial ℝ) : Cint w (p + q) = Cint w p + Cint w q := by
  unfold Cint
  rw [← MeasureTheory.integral_add (C_integrable w hw p) (C_integrable w hw q)]
  simp [add_mul]

theorem C_smul (w : ℝ → ℝ) (c : ℝ) (p : Polynomial ℝ) : Cint w (Polynomial.C c * p) = c * Cint w p := by
  unfold Cint
  rw [← MeasureTheory.integral_const_mul]
  simp [mul_assoc]

theorem C_sum (w : ℝ → ℝ) (hw : IsWeight w) {ι : Type} (s : Finset ι) (f : ι → Polynomial ℝ) :
    Cint w (∑ i ∈ s, f i) = ∑ i ∈ s, Cint w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cint]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, C_add w hw, ih]

theorem C_nonneg (w : ℝ → ℝ) (hw : IsWeight w) (p : Polynomial ℝ) (hp : ∀ x, 0 ≤ p.eval x) : 0 ≤ Cint w p :=
  MeasureTheory.integral_nonneg fun x => mul_nonneg (hp x) (hw.1.choose_spec x).1.le

theorem C_pos (w : ℝ → ℝ) (hw : IsWeight w) (p : Polynomial ℝ) (hp : ∀ x, 0 ≤ p.eval x) (h0 : p ≠ 0) :
    0 < Cint w p := by
  have hw0 : ∀ x, 0 < w x := fun x => (hw.1.choose_spec x).1
  unfold Cint
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hp x) (hw0 x).le) (C_integrable w hw p)]
  have : Function.support (fun x => p.eval x * w x) = {x | p.eval x ≠ 0} := by
    ext x; simp [(hw0 x).ne']
  rw [this]
  apply IsOpen.measure_pos
  · exact isOpen_ne_fun p.continuous continuous_const
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply h0
    apply Polynomial.funext
    intro x
    by_contra hx
    have : x ∈ {x | p.eval x ≠ 0} := by simpa using hx
    rw [hne] at this; exact this

theorem C_orth (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ)
    (q : Polynomial ℝ) (hq : q.natDegree < n) : Cint w (P n * q) = 0 := by
  rw [q.as_sum_range' n hq, Finset.mul_sum, C_sum w hw]
  apply Finset.sum_eq_zero
  intro i hi
  have := (hP n).2.2 i (Finset.mem_range.1 hi)
  have e : P n * Polynomial.monomial i (q.coeff i) = Polynomial.C (q.coeff i) * (P n * Polynomial.X^i) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
  rw [e, C_smul]
  unfold Cint
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [this, mul_zero]

theorem C_noquad (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ)
    (q : Polynomial ℝ) (hq : q.natDegree = 2) (h0 : ∀ x, 0 ≤ q.eval x) : ¬ q ∣ P n := by
  rintro ⟨g, hg⟩
  have hPn0 : P n ≠ 0 := (hP n).1.ne_zero
  have hg0 : g ≠ 0 := by rintro rfl; exact hPn0 (by rw [hg, mul_zero])
  have hq0 : q ≠ 0 := by rintro rfl; exact hPn0 (by rw [hg, zero_mul])
  have hd : (P n).natDegree = 2 + g.natDegree := by rw [hg, Polynomial.natDegree_mul hq0 hg0, hq]
  rw [(hP n).2.1] at hd
  have h1 := C_orth w hw P hP n g (by omega)
  have h2 := C_pos w hw (P n * g) (by
    intro x; rw [hg]; simp only [Polynomial.eval_mul]
    have := h0 x
    nlinarith [mul_nonneg this (mul_self_nonneg (g.eval x))]) (mul_ne_zero hPn0 hg0)
  linarith

theorem C_roots (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ) :
    (P n).roots.Nodup ∧ (P n).roots.card = n := by
  have hPn0 : P n ≠ 0 := (hP n).1.ne_zero
  constructor
  · rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [Polynomial.count_roots]
    by_contra h
    push Not at h
    have := (Polynomial.le_rootMultiplicity_iff hPn0).1 (show 2 ≤ _ from h)
    refine C_noquad w hw P hP n _ ?_ ?_ this
    · simp [Polynomial.natDegree_pow]
    · intro x; simp only [Polynomial.eval_pow]; positivity
  · obtain ⟨q, h1, h2, h3⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul (P n)
    rw [(hP n).2.1] at h2
    by_contra hne
    have hqd : q.natDegree ≠ 0 := by omega
    have hq0 : q ≠ 0 := by rintro rfl; simp at hqd
    have hqP : q ∣ P n := ⟨_, by rw [mul_comm]; exact h1.symm⟩
    obtain ⟨z, hz⟩ := Complex.exists_root (f := q.map (algebraMap ℝ ℂ)) (by
      rw [Polynomial.degree_map]; exact Polynomial.natDegree_pos_iff_degree_pos.1 (by omega))
    have hz' : Polynomial.aeval z q = 0 := by
      rw [Polynomial.IsRoot, Polynomial.eval_map] at hz
      exact hz
    by_cases him : z.im = 0
    · have hzr : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
      rw [hzr] at hz'
      have : q.eval z.re = 0 := by
        have h5 : Polynomial.aeval ((z.re : ℝ) : ℂ) q = ((q.eval z.re : ℝ) : ℂ) := by
          have := Polynomial.aeval_algebraMap_apply ℂ z.re q
          simpa using this
        rw [h5] at hz'; exact_mod_cast hz'
      have : z.re ∈ q.roots := (Polynomial.mem_roots hq0).2 this
      rw [h3] at this; simp at this
    · have hdv := (Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero q hz' him).trans hqP
      refine C_noquad w hw P hP n _ ?_ ?_ hdv
      · have : (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C (‖z‖ ^ 2) : Polynomial ℝ) =
          Polynomial.C 1 * Polynomial.X^2 + Polynomial.C (-(2*z.re)) * Polynomial.X + Polynomial.C (‖z‖^2) := by
          simp only [Polynomial.C_neg, map_one, one_mul]; ring
        rw [this]; exact Polynomial.natDegree_quadratic one_ne_zero
      · intro x
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
        have : ‖z‖^2 = z.re^2 + z.im^2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [this]; nlinarith [sq_nonneg (x - z.re), sq_nonneg z.im]

theorem C_gauss (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (Z : Finset ℝ) (l : ℝ → ℝ), (P n).roots = Z.val ∧ Z.card = n ∧ (∀ z ∈ Z, 0 < l z) ∧
      ∀ f : Polynomial ℝ, f.natDegree < 2 * n → Cint w f = ∑ z ∈ Z, l z * f.eval z := by
  classical
  obtain ⟨h1, h2⟩ := C_roots w hw P hP n
  have hPn0 : P n ≠ 0 := (hP n).1.ne_zero
  set Z : Finset ℝ := ⟨(P n).roots, h1⟩ with hZ
  have hcard : Z.card = n := h2
  have hroot : ∀ z ∈ Z, (P n).eval z = 0 := fun z hz => (Polynomial.mem_roots hPn0).1 (show z ∈ (P n).roots from hz)
  have hinj : Set.InjOn (id : ℝ → ℝ) (Z : Set ℝ) := Function.injective_id.injOn
  have hquad : ∀ f : Polynomial ℝ, f.natDegree < 2 * n → Cint w f = ∑ z ∈ Z, Cint w (Lagrange.basis Z id z) * f.eval z := by
    intro f hf
    have e := Polynomial.modByMonic_add_div f (P n)
    have hr : (f %ₘ P n).degree < Z.card := by
      have := Polynomial.degree_modByMonic_lt f (hP n).1
      rw [Polynomial.degree_eq_natDegree hPn0, (hP n).2.1] at this
      rw [hcard]; exact this
    have h3 : Cint w f = Cint w (f %ₘ P n) := by
      conv_lhs => rw [← e]
      rw [C_add w hw, C_orth w hw P hP n (f /ₘ P n) (by
        rw [Polynomial.natDegree_divByMonic _ (hP n).1, (hP n).2.1]; omega), add_zero]
    rw [h3, Lagrange.eq_interpolate hinj hr, Lagrange.interpolate_apply, C_sum w hw]
    apply Finset.sum_congr rfl
    intro z hz
    rw [C_smul, mul_comm]
    congr 1
    have := congrArg (Polynomial.eval z) e
    rw [Polynomial.eval_add, Polynomial.eval_mul, hroot z hz, zero_mul, add_zero] at this
    exact this
  refine ⟨Z, fun z => Cint w (Lagrange.basis Z id z), rfl, hcard, ?_, hquad⟩
  intro z hz
  have hb0 : Lagrange.basis Z id z ≠ 0 := Lagrange.basis_ne_zero hinj hz
  have h4 := hquad (Lagrange.basis Z id z ^ 2) (by
    rw [Polynomial.natDegree_pow, Lagrange.natDegree_basis hinj hz, hcard]; omega)
  rw [Finset.sum_eq_single z] at h4
  · have h5 := Lagrange.eval_basis_self hinj hz
    simp only [id] at h5
    have h6 : (Lagrange.basis Z id z).eval z = 1 := h5
    rw [Polynomial.eval_pow, h6, one_pow, mul_one] at h4
    show 0 < Cint w (Lagrange.basis Z id z)
    rw [← h4]
    exact C_pos w hw _ (by intro x; rw [Polynomial.eval_pow]; positivity) (pow_ne_zero _ hb0)
  · intro b hb hbz
    have h5 : (Lagrange.basis Z id z).eval b = 0 := Lagrange.eval_basis_of_ne (v := id) (Ne.symm hbz) hb
    rw [Polynomial.eval_pow, h5]; ring
  · intro h; exact absurd hz h

theorem C_ends (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ) (hn : 1 ≤ n) :
    leastZero (P n) ∈ (P n).roots ∧ Cv (P n) ∈ (P n).roots ∧
    ∀ z ∈ (P n).roots, leastZero (P n) ≤ z ∧ z ≤ Cv (P n) := by
  have hfin : {x : ℝ | x ∈ (P n).roots}.Finite := (Multiset.finite_toSet (P n).roots)
  have hne : {x : ℝ | x ∈ (P n).roots}.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [(C_roots w hw P hP n).2]; omega : 0 < (P n).roots.card)
    exact ⟨a, ha⟩
  exact ⟨hne.csInf_mem hfin, hne.csSup_mem hfin, fun z hz => ⟨csInf_le hfin.bddBelow hz, le_csSup hfin.bddAbove hz⟩⟩

theorem C_rule (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ) (hn : 1 ≤ n)
    (f : Polynomial ℝ) (hf : f.natDegree < 2 * n)
    (h : ∀ x, leastZero (P n) ≤ x → x ≤ Cv (P n) → 0 ≤ f.eval x) : 0 ≤ Cint w f := by
  obtain ⟨Z, l, h1, h2, h3, h4⟩ := C_gauss w hw P hP n hn
  rw [h4 f hf]
  apply Finset.sum_nonneg
  intro z hz
  have := (C_ends w hw P hP n hn).2.2 z (by rw [h1]; exact hz)
  exact mul_nonneg (h3 z hz).le (h z this.1 this.2)

theorem C_eig (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ) (hn : 1 ≤ n)
    (r : ℝ) (hr : r ∈ (P n).roots) : ∃ q : Polynomial ℝ, q.natDegree = n - 1 ∧ 0 < Cint w (q^2) ∧
      Cint w ((Polynomial.X - Polynomial.C r) * q^2) = 0 := by
  have hPn0 : P n ≠ 0 := (hP n).1.ne_zero
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 ((Polynomial.mem_roots hPn0).1 hr)
  have hq0 : q ≠ 0 := by rintro rfl; exact hPn0 (by rw [hq, mul_zero])
  have hd : (P n).natDegree = 1 + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0, Polynomial.natDegree_X_sub_C]
  rw [(hP n).2.1] at hd
  refine ⟨q, by omega, C_pos w hw _ (by intro x; rw [Polynomial.eval_pow]; positivity) (pow_ne_zero _ hq0), ?_⟩
  have : (Polynomial.X - Polynomial.C r) * q^2 = P n * q := by rw [hq]; ring
  rw [this]; exact C_orth w hw P hP n q (by omega)

theorem D_step (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ) (hn : 1 ≤ n) :
    leastZero (P (n+1)) ≤ leastZero (P n) ∧ Cv (P n) ≤ Cv (P (n+1)) := by
  obtain ⟨hu, hv, -⟩ := C_ends w hw P hP n hn
  constructor
  · obtain ⟨q, h1, h2, h3⟩ := C_eig w hw P hP n hn _ hu
    have := C_rule w hw P hP (n+1) (by omega) ((Polynomial.X - Polynomial.C (leastZero (P (n+1)))) * q^2) (by
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_pow]; omega) (by
      intro x hx _
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
      exact mul_nonneg (by linarith) (sq_nonneg _))
    have e : (Polynomial.X - Polynomial.C (leastZero (P (n+1)))) * q^2 = (Polynomial.X - Polynomial.C (leastZero (P n))) * q^2
        + Polynomial.C (leastZero (P n) - leastZero (P (n+1))) * q^2 := by rw [Polynomial.C_sub]; ring
    rw [e, C_add w hw, h3, C_smul, zero_add] at this
    by_contra hlt
    push Not at hlt
    nlinarith
  · obtain ⟨q, h1, h2, h3⟩ := C_eig w hw P hP n hn _ hv
    have := C_rule w hw P hP (n+1) (by omega) ((Polynomial.C (Cv (P (n+1))) - Polynomial.X) * q^2) (by
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      have : (Polynomial.C (Cv (P (n+1))) - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        rw [← neg_sub, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
      rw [Polynomial.natDegree_pow]; omega) (by
      intro x _ hx
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
      exact mul_nonneg (by linarith) (sq_nonneg _))
    have e : (Polynomial.C (Cv (P (n+1))) - Polynomial.X) * q^2 = Polynomial.C (-1) * ((Polynomial.X - Polynomial.C (Cv (P n))) * q^2)
        + Polynomial.C (Cv (P (n+1)) - Cv (P n)) * q^2 := by rw [Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_1]; ring
    rw [e, C_add w hw, C_smul, h3, C_smul, mul_zero, zero_add] at this
    by_contra hlt
    push Not at hlt
    nlinarith

theorem D_nest (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (m n : ℕ) (hm : 1 ≤ m)
    (hmn : m ≤ n) : leastZero (P n) ≤ leastZero (P m) ∧ Cv (P m) ≤ Cv (P n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨le_refl _, le_refl _⟩
  | succ k hk ih =>
    have := D_step w hw P hP k (by omega)
    exact ⟨this.1.trans ih.1, ih.2.trans this.2⟩

theorem D_sup (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ)
    (p : Polynomial ℝ) (hp : p.natDegree < n) (K : ℝ)
    (h : ∀ x, leastZero (P n) ≤ x → x ≤ Cv (P n) → |p.eval x| ≤ K) : Cint w (p^2) ≤ Cint w 1 * K^2 := by
  have := C_rule w hw P hP n (by omega) (Polynomial.C (K^2) * 1 + Polynomial.C (-1) * p^2) (by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    have h1 : (Polynomial.C (K^2) * 1 : Polynomial ℝ).natDegree = 0 := by rw [mul_one]; exact Polynomial.natDegree_C _
    have h2 : (Polynomial.C (-1) * p^2 : Polynomial ℝ).natDegree ≤ 2 * p.natDegree := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_pow]
    rw [h1]; omega) (by
    intro x h1 h2
    have := h x h1 h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow]
    have h3 : (p.eval x)^2 ≤ K^2 := by rw [← sq_abs]; gcongr
    linarith)
  rw [C_add w hw, C_smul, C_smul] at this
  linarith

theorem D_var (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ) (hn : 1 ≤ n)
    (r : ℝ) (hr : r ∈ (P n).roots) : ∃ q : Polynomial ℝ, q.natDegree = n - 1 ∧ 0 < Cint w (q^2) ∧
      Cint w ((Polynomial.X - Polynomial.C r)^2 * q^2) ≤ (Cv (P (n+1)) - r) * (r - leastZero (P (n+1))) * Cint w (q^2) := by
  obtain ⟨q, h1, h2, h3⟩ := C_eig w hw P hP n hn r hr
  refine ⟨q, h1, h2, ?_⟩
  set A := Cv (P (n+1)) - r with hA
  set B := r - leastZero (P (n+1)) with hB
  have e : (Polynomial.C A - (Polynomial.X - Polynomial.C r)) * ((Polynomial.X - Polynomial.C r) + Polynomial.C B) * q^2 =
      Polynomial.C (A*B) * q^2 + (Polynomial.C (A - B) * ((Polynomial.X - Polynomial.C r) * q^2)
        + Polynomial.C (-1) * ((Polynomial.X - Polynomial.C r)^2 * q^2)) := by
    simp only [Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_mul]; ring
  have := C_rule w hw P hP (n+1) (by omega) ((Polynomial.C A - (Polynomial.X - Polynomial.C r)) * ((Polynomial.X - Polynomial.C r) + Polynomial.C B) * q^2) (by
    have d1 : (Polynomial.C A - (Polynomial.X - Polynomial.C r) : Polynomial ℝ).natDegree ≤ 1 := by
      have : (Polynomial.C A - (Polynomial.X - Polynomial.C r) : Polynomial ℝ) = -(Polynomial.X - Polynomial.C (A + r)) := by
        rw [Polynomial.C_add]; ring
      rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    have d2 : ((Polynomial.X - Polynomial.C r) + Polynomial.C B : Polynomial ℝ).natDegree ≤ 1 := by
      have : ((Polynomial.X - Polynomial.C r) + Polynomial.C B : Polynomial ℝ) = (Polynomial.X - Polynomial.C (r - B)) := by
        rw [show (Polynomial.C (r - B) : Polynomial ℝ) = Polynomial.C r - Polynomial.C B from Polynomial.C_sub]; ring
      rw [this, Polynomial.natDegree_X_sub_C]
    have d3 : (q^2).natDegree = 2 * q.natDegree := Polynomial.natDegree_pow _ _
    have d4 := Polynomial.natDegree_mul_le (p := (Polynomial.C A - (Polynomial.X - Polynomial.C r)) * ((Polynomial.X - Polynomial.C r) + Polynomial.C B)) (q := q^2)
    have d5 := Polynomial.natDegree_mul_le (p := (Polynomial.C A - (Polynomial.X - Polynomial.C r))) (q := ((Polynomial.X - Polynomial.C r) + Polynomial.C B))
    omega) (by
    intro x hx1 hx2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
    refine mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _) <;> simp only [hA, hB] <;> linarith)
  rw [e, C_add w hw, C_add w hw, C_smul, C_smul, C_smul, h3] at this
  linarith

theorem D_sep (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (m n : ℕ) (hm : 1 ≤ m)
    (hmn : m < n) (a b : ℝ) (ha : a ∈ (P m).roots) (hb : b ∈ (P m).roots) (hab : a < b) :
    ∃ z ∈ (P n).roots, a < z ∧ z < b := by
  have hPm0 : P m ≠ 0 := (hP m).1.ne_zero
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.2 ((Polynomial.mem_roots hPm0).1 ha)
  have hrb : r.eval b = 0 := by
    have := (Polynomial.mem_roots hPm0).1 hb
    rw [Polynomial.IsRoot, hr, Polynomial.eval_mul] at this
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 hrb
  have hPq : P m = (Polynomial.X - Polynomial.C a) * ((Polynomial.X - Polynomial.C b) * q) := by rw [hr, hq]
  have hq0 : q ≠ 0 := by rintro rfl; exact hPm0 (by rw [hPq]; simp)
  have hd : (P m).natDegree = 1 + (1 + q.natDegree) := by
    rw [hPq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (mul_ne_zero (Polynomial.X_sub_C_ne_zero b) hq0),
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero b) hq0, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  rw [(hP m).2.1] at hd
  have h0 : Cint w (P m * q) = 0 := C_orth w hw P hP m q (by omega)
  obtain ⟨Z, l, h1, h2, h3, h4⟩ := C_gauss w hw P hP n (by omega)
  rw [h4 _ (by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [(hP m).2.1]; omega)] at h0
  by_contra hno
  push Not at hno
  have hnn : ∀ z ∈ Z, 0 ≤ l z * (P m * q).eval z := by
    intro z hz
    apply mul_nonneg (h3 z hz).le
    have h5 := hno z (by rw [h1]; exact hz)
    have : (P m * q).eval z = ((z - a) * (z - b)) * (q.eval z)^2 := by
      rw [hPq]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
    rw [this]
    apply mul_nonneg _ (sq_nonneg _)
    by_cases h6 : a < z
    · exact mul_nonneg (by linarith) (by linarith [h5 h6])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
  have hsub : Z.val ≤ (P m).roots := by
    rw [Multiset.le_iff_subset Z.nodup]
    intro z hz
    rw [Polynomial.mem_roots hPm0]
    rcases mul_eq_zero.1 (h7 z hz) with h | h
    · exact absurd h (h3 z hz).ne'
    · rw [Polynomial.eval_mul] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · rw [Polynomial.IsRoot, hPq]; simp [h]
  have := Multiset.card_le_card hsub
  rw [(C_roots w hw P hP m).2] at this
  have h2' : Multiset.card Z.val = n := h2
  omega

theorem D_count (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (m n : ℕ) (hm : 1 ≤ m)
    (hmn : m < n) (p q : ℝ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a b x, p a → p b → a < x → x < b → q x) :
    ((P m).roots.filter p).card ≤ ((P n).roots.filter q).card + 1 := by
  have n1 := (C_roots w hw P hP m).1.filter p
  have n2 := (C_roots w hw P hP n).1.filter q
  refine Finset.card_le_of_interleaved (s := ⟨_, n1⟩) (t := ⟨_, n2⟩) ?_
  intro x hx y hy hxy _
  have hx' := Multiset.mem_filter.1 (show x ∈ (P m).roots.filter p from hx)
  have hy' := Multiset.mem_filter.1 (show y ∈ (P m).roots.filter p from hy)
  obtain ⟨z, hz, h1, h2⟩ := D_sep w hw P hP m n hm hmn x y hx'.1 hy'.1 hxy
  exact ⟨z, show z ∈ (P n).roots.filter q from Multiset.mem_filter.2 ⟨hz, h x y z hx'.2 hy'.2 h1 h2⟩, h1, h2⟩

theorem D_min (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ)
    (Q : Polynomial ℝ) (hQ : Q.Monic) (hd : Q.natDegree = n) : Cint w ((P n)^2) ≤ Cint w (Q^2) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · have h1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ (by omega)
    have h2 : P n = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hP n).1 (by rw [(hP n).2.1]; omega)
    rw [h1, h2]
  have hlt : (Q - P n).natDegree < n := by
    by_cases h : Q - P n = 0
    · rw [h]; simpa using hn
    have := Polynomial.degree_sub_lt (p := Q) (q := P n) (by
      rw [Polynomial.degree_eq_natDegree hQ.ne_zero, Polynomial.degree_eq_natDegree (hP n).1.ne_zero, hd, (hP n).2.1])
      hQ.ne_zero (by rw [hQ.leadingCoeff, (hP n).1.leadingCoeff])
    have := Polynomial.natDegree_lt_natDegree h this
    omega
  have e : Q^2 = (P n)^2 + (Polynomial.C 2 * (P n * (Q - P n)) + (Q - P n)^2) := by
    have : (Polynomial.C 2 : Polynomial ℝ) = 2 := rfl
    rw [this]; ring
  rw [e, C_add w hw, C_add w hw, C_smul, C_orth w hw P hP n _ hlt]
  have := C_nonneg w hw ((Q - P n)^2) (by intro x; rw [Polynomial.eval_pow]; positivity)
  linarith

theorem D_L2 (w : ℝ → ℝ) (hw : IsWeight w) (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (a b s : ℝ) (hab : a < b)
    (h : ∀ x, a < x → x < b → Real.exp (-s) ≤ w x) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    (p.eval x)^2 ≤ 128 * (d+1)^2 / (b-a) * Real.exp s * Cint w (p^2) := by
  refine (B_nik d p hp a b hab x hx).trans ?_
  have hL : 0 < b - a := by linarith
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hw0 : ∀ x, 0 < w x := fun x => (hw.1.choose_spec x).1
  have hi := C_integrable w hw (p^2)
  rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc ∫ y in Set.Ioo a b, (p.eval y)^2 ≤ ∫ y in Set.Ioo a b, Real.exp s * ((p^2).eval y * w y) := by
        apply MeasureTheory.setIntegral_mono_on
        · exact ((p.continuous.pow 2).integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioo_subset_Icc_self
        · exact (hi.const_mul _).integrableOn
        · exact measurableSet_Ioo
        · intro y hy
          have h1 := h y hy.1 hy.2
          rw [Polynomial.eval_pow]
          have h2 : 1 ≤ Real.exp s * w y := by
            have : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
            rw [← this]; gcongr
          nlinarith [sq_nonneg (p.eval y)]
    _ = Real.exp s * ∫ y in Set.Ioo a b, ((p^2).eval y * w y) := MeasureTheory.integral_const_mul _ _
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply MeasureTheory.setIntegral_le_integral hi
        exact Filter.Eventually.of_forall fun y => mul_nonneg (by rw [Polynomial.eval_pow]; positivity) (hw0 y).le

theorem D_lt (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) (n : ℕ) (hn : 2 ≤ n) :
    leastZero (P n) < Cv (P n) := by
  obtain ⟨h1, h2, h3⟩ := C_ends w hw P hP n (by omega)
  by_contra h
  have hall : ∀ z ∈ (P n).roots, z = leastZero (P n) := fun z hz => le_antisymm (by linarith [(h3 z hz).2]) (h3 z hz).1
  have h4 := Multiset.eq_replicate_card.2 hall
  have h5 := (C_roots w hw P hP n).1
  rw [h4, (C_roots w hw P hP n).2] at h5
  have := Multiset.nodup_iff_count_le_one.1 h5 (leastZero (P n))
  rw [Multiset.count_replicate_self] at this
  omega

noncomputable def Eb (X : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ := sSup {x : ℝ | X ≤ x ∧ Real.exp (-s) ≤ g x}

theorem E_bdd (X : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hi : MeasureTheory.Integrable g)
    (ha : AntitoneOn g (Set.Ici X)) (s : ℝ) : BddAbove {x : ℝ | X ≤ x ∧ Real.exp (-s) ≤ g x} := by
  refine ⟨X + (∫ x, g x) * Real.exp s, ?_⟩
  rintro x ⟨h1, h2⟩
  have h3 : ∫ y in Set.Ioc X x, Real.exp (-s) ≤ ∫ y in Set.Ioc X x, g y := by
    apply MeasureTheory.setIntegral_mono_on
    · exact MeasureTheory.integrableOn_const (by simp)
    · exact hi.integrableOn
    · exact measurableSet_Ioc
    · intro y hy
      exact h2.trans (ha (show X ≤ y from hy.1.le) h1 hy.2)
  have h4 : ∫ y in Set.Ioc X x, g y ≤ ∫ y, g y :=
    MeasureTheory.setIntegral_le_integral hi (Filter.Eventually.of_forall fun y => (hg y).le)
  rw [MeasureTheory.setIntegral_const] at h3
  simp only [Real.volume_real_Ioc_of_le h1, smul_eq_mul] at h3
  have h5 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have h6 := mul_le_mul_of_nonneg_right (h3.trans h4) (Real.exp_pos s).le
  have h7 : (x - X) * Real.exp (-s) * Real.exp s = x - X := by rw [mul_assoc, mul_comm (Real.exp (-s)), h5, mul_one]
  linarith

theorem E_le (X : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hi : MeasureTheory.Integrable g)
    (ha : AntitoneOn g (Set.Ici X)) (s x : ℝ) (hx : X ≤ x) (h : Real.exp (-s) ≤ g x) : x ≤ Eb X g s :=
  le_csSup (E_bdd X g hg hi ha s) ⟨hx, h⟩

theorem E_low (X : ℝ) (hX : 0 < X) (g : ℝ → ℝ)
    (ha : AntitoneOn g (Set.Ici X)) (s x : ℝ) (hx : X ≤ x) (h : x < Eb X g s) : Real.exp (-s) ≤ g x := by
  have hne : {x : ℝ | X ≤ x ∧ Real.exp (-s) ≤ g x}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold Eb at h
    rw [hne, Real.sSup_empty] at h; linarith
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne h
  exact hy.2.trans (ha hx hy.1 hxy.le)

theorem E_nonneg (X : ℝ) (hX : 0 < X) (g : ℝ → ℝ) (s : ℝ) : 0 ≤ Eb X g s :=
  Real.sSup_nonneg fun x hx => hX.le.trans hx.1

theorem E_mono (X : ℝ) (hX : 0 < X) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hi : MeasureTheory.Integrable g)
    (ha : AntitoneOn g (Set.Ici X)) (s t : ℝ) (hst : s ≤ t) : Eb X g s ≤ Eb X g t := by
  by_contra h
  push Not at h
  have h0 := E_nonneg X hX g t
  by_cases hm : X ≤ Eb X g t
  · have h1 := E_low X hX g ha s ((Eb X g t + Eb X g s)/2) (by linarith) (by linarith)
    have := E_le X g hg hi ha t _ (by linarith) ((Real.exp_le_exp.2 (by linarith)).trans h1)
    linarith
  · push Not at hm
    by_cases h2 : X < Eb X g s
    · have h1 := E_low X hX g ha s X (le_refl _) h2
      have := E_le X g hg hi ha t _ (le_refl _) ((Real.exp_le_exp.2 (by linarith)).trans h1)
      linarith
    · have hemp : {x : ℝ | X ≤ x ∧ Real.exp (-s) ≤ g x}.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        unfold Eb at h h0
        rw [hne, Real.sSup_empty] at h; linarith
      obtain ⟨y, hy1, hy2⟩ := hemp
      have := E_le X g hg hi ha t y hy1 ((Real.exp_le_exp.2 (by linarith)).trans hy2)
      linarith

theorem E_top (X : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hi : MeasureTheory.Integrable g)
    (ha : AntitoneOn g (Set.Ici X)) : Filter.Tendsto (Eb X g) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  filter_upwards [Filter.eventually_ge_atTop (-Real.log (g (max R X)))] with s hs
  refine (le_max_left R X).trans (E_le X g hg hi ha s _ (le_max_right _ _) ?_)
  rw [← Real.exp_log (hg (max R X))]
  exact Real.exp_le_exp.2 (by linarith)

theorem F_calc (A B c : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (h1 : A + B < 1) (h2 : B - A ≤ 1)
    (h : ∀ β, 0 < β → β ≤ Real.pi → c * β ≤ Real.arccos (A + B * Real.cos β) - Real.arccos (A + B)) : False := by
  by_cases h3 : A + B ≤ -1
  · have hB0 : B = 0 := by linarith
    have := h Real.pi Real.pi_pos le_rfl
    rw [hB0] at this
    simp at this
    nlinarith [Real.pi_pos]
  push Not at h3
  have d1 : HasDerivAt (fun β => A + B * Real.cos β) (B * (-Real.sin 0)) 0 :=
    ((Real.hasDerivAt_cos 0).const_mul B).const_add A
  have d2 : HasDerivAt Real.arccos (-(1 / √(1 - (A+B)^2))) (A + B * Real.cos 0) := by
    have := Real.hasDerivAt_arccos (x := A + B) (by linarith) (by linarith)
    simpa using this
  have d3 := d2.comp (0:ℝ) d1
  simp only [Real.sin_zero, neg_zero, mul_zero] at d3
  have d4 := hasDerivAt_iff_tendsto_slope.1 d3
  have d5 := d4.mono_left (nhdsWithin_mono (0:ℝ) (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  have d6 : c ≤ 0 := by
    refine ge_of_tendsto d5 ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with β hβ
    have := h β hβ.1 hβ.2.le
    rw [slope_def_field, le_div_iff₀ (by linarith [hβ.1])]
    simpa using this
  linarith

theorem F_ext (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P)
    (h : ∀ c : ℝ, 0 < c → c < 1 →
      Filter.Tendsto (fun n : ℕ => zeroSpan (P ⌊c * (n : ℝ)⌋₊) / zeroSpan (P n)) Filter.atTop (nhds 1)) :
    SlowlyVaryingSpans P := by
  have hpos : ∀ n, 2 ≤ n → 0 < zeroSpan (P n) := fun n hn => sub_pos.2 (D_lt w hw P hP n hn)
  have hmono : ∀ m n, 1 ≤ m → m ≤ n → zeroSpan (P m) ≤ zeroSpan (P n) := fun m n h1 h2 => by
    have := D_nest w hw P hP m n h1 h2
    exact sub_le_sub this.2 this.1
  intro c hc
  rcases lt_trichotomy c 1 with h1 | h1 | h1
  · exact h c hc h1
  · subst h1
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [one_mul, Nat.floor_natCast, div_self (hpos n hn).ne']
  · have hr0 : 0 < 1/(2*c) := by positivity
    have hr1 : 1/(2*c) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hk : Filter.Tendsto (fun n : ℕ => ⌊c * (n:ℝ)⌋₊) Filter.atTop Filter.atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    have hk2 : Filter.Tendsto (fun n : ℕ => ⌊1/(2*c) * (n:ℝ)⌋₊) Filter.atTop Filter.atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr0)
    have h3 := ((h _ hr0 hr1).comp hk).inv₀ one_ne_zero
    rw [inv_one] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      rw [le_div_iff₀ (hpos n hn), one_mul]
      apply hmono n _ (by omega)
      apply Nat.le_floor
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    · filter_upwards [Filter.eventually_ge_atTop 2, (hk2.comp hk).eventually_ge_atTop 2] with n hn h4
      simp only [Function.comp] at h4 ⊢
      rw [inv_div]
      have h5 : ⌊1/(2*c) * ((⌊c * (n:ℝ)⌋₊ : ℕ) : ℝ)⌋₊ ≤ n := by
        apply Nat.floor_le_of_le
        have h6 := Nat.floor_le (show 0 ≤ c * (n:ℝ) by positivity)
        calc 1/(2*c) * ((⌊c * (n:ℝ)⌋₊ : ℕ) : ℝ) ≤ 1/(2*c) * (c * n) := by gcongr
          _ = n/2 := by field_simp
          _ ≤ n := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n
                      linarith
      have h7 := hpos _ h4
      apply div_le_div_of_nonneg_left _ h7 (hmono _ _ (by omega) h5)
      exact (hpos _ (h4.trans (Nat.floor_le_of_le (by
        have h6 : (0:ℝ) ≤ ((⌊c * (n:ℝ)⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith)))).le

theorem F_main (w : ℝ → ℝ) (hw : IsWeight w) (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P)
    (hA : AngularLaw P) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    Filter.Tendsto (fun n : ℕ => zeroSpan (P ⌊c * (n : ℝ)⌋₊) / zeroSpan (P n)) Filter.atTop (nhds 1) := by
  classical
  have hpos : ∀ n, 2 ≤ n → 0 < zeroSpan (P n) := fun n hn => sub_pos.2 (D_lt w hw P hP n hn)
  have hk : Filter.Tendsto (fun n : ℕ => ⌊c * (n:ℝ)⌋₊) Filter.atTop Filter.atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  rw [Filter.tendsto_iff_ultrafilter]
  intro g hg
  set m : ℕ → ℕ := fun n => ⌊c * (n:ℝ)⌋₊ with hm
  have hbase : ∀ᶠ n in Filter.atTop, 2 ≤ m n ∧ m n < n := by
    filter_upwards [hk.eventually_ge_atTop 2, Filter.eventually_ge_atTop 1] with n h1 h2
    refine ⟨h1, (Nat.floor_lt (by positivity)).2 ?_⟩
    have : (1:ℝ) ≤ n := by exact_mod_cast h2
    nlinarith
  set Bn : ℕ → ℝ := fun n => zeroSpan (P (m n)) / zeroSpan (P n) with hBn
  set An : ℕ → ℝ := fun n => (leastZero (P (m n)) + Cv (P (m n)) - leastZero (P n) - Cv (P n)) / zeroSpan (P n) with hAn
  have hspan : ∀ n, zeroSpan (P n) = Cv (P n) - leastZero (P n) := fun n => rfl
  have hAB : ∀ᶠ n in (g : Filter ℕ), 0 ≤ Bn n ∧ An n + Bn n ≤ 1 ∧ Bn n - An n ≤ 1 := by
    apply hg
    filter_upwards [hbase] with n hn
    have h1 := hpos n (by omega)
    have h2 := hpos _ hn.1
    have h3 := D_nest w hw P hP (m n) n (by omega) hn.2.le
    refine ⟨by positivity, ?_, ?_⟩
    · simp only [hAn, hBn]
      rw [← add_div, div_le_one h1, hspan, hspan]; linarith
    · simp only [hAn, hBn]
      rw [← sub_div, div_le_one h1, hspan, hspan]; linarith
  obtain ⟨B, -, hBlim⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).ultrafilter_le_nhds (g.map Bn) (by
    rw [Filter.le_principal_iff]
    change ∀ᶠ n in (g : Filter ℕ), Bn n ∈ Set.Icc (-1:ℝ) 1
    filter_upwards [hAB] with n hn
    constructor <;> linarith [hn.1, hn.2.1, hn.2.2])
  obtain ⟨A, -, hAlim⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).ultrafilter_le_nhds (g.map An) (by
    rw [Filter.le_principal_iff]
    change ∀ᶠ n in (g : Filter ℕ), An n ∈ Set.Icc (-1:ℝ) 1
    filter_upwards [hAB] with n hn
    constructor <;> linarith [hn.1, hn.2.1, hn.2.2])
  have hB : Filter.Tendsto Bn g (nhds B) := hBlim
  have hA' : Filter.Tendsto An g (nhds A) := hAlim
  have hB0 : 0 ≤ B := ge_of_tendsto hB (hAB.mono fun n h => h.1)
  have hAB1 : A + B ≤ 1 := le_of_tendsto (hA'.add hB) (hAB.mono fun n h => h.2.1)
  have hAB2 : B - A ≤ 1 := le_of_tendsto (hB.sub hA') (hAB.mono fun n h => h.2.2)
  have key : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ Real.pi →
      c * (β - α) ≤ Real.arccos (A + B * Real.cos β) - Real.arccos (A + B * Real.cos α) := by
    intro α β hα hαβ hβ
    apply le_of_forall_pos_le_add
    intro η hη
    set lo := Real.arccos (A + B * Real.cos α) with hlo
    set hi := Real.arccos (A + B * Real.cos β) with hhi
    have hcos : Real.cos β ≤ Real.cos α := Real.cos_le_cos_of_nonneg_of_le_pi hα hβ hαβ.le
    have hlohi : lo ≤ hi := Real.arccos_le_arccos (by nlinarith)
    set α' := max (lo - η/2) 0 with hα'
    set β' := min (hi + η/2) Real.pi with hβ'
    have hlo0 := Real.arccos_nonneg (A + B * Real.cos α)
    have hhi0 := Real.arccos_le_pi (A + B * Real.cos β)
    have hlopi := Real.arccos_le_pi (A + B * Real.cos α)
    have hhi00 := Real.arccos_nonneg (A + B * Real.cos β)
    have hpi := Real.pi_pos
    have hab' : α' < β' := by
      rw [hα', hβ', max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by linarith, by linarith⟩, by linarith, hpi⟩
    have l1 := (hA α β hα hαβ hβ).comp hk
    have l2 := hA α' β' (le_max_right _ _) hab' (min_le_right _ _)
    have l3 : Filter.Tendsto (fun n : ℕ => ((m n : ℕ) : ℝ) / n) Filter.atTop (nhds c) := by
      exact (tendsto_nat_floor_mul_div_atTop hc.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have l4 : Filter.Tendsto (fun n : ℕ => 1/(n:ℝ)) Filter.atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
    have e1 : Filter.Tendsto (fun n => Real.arccos (An n + Bn n * Real.cos β)) g (nhds hi) :=
      (Real.continuous_arccos.tendsto _).comp (hA'.add (hB.mul_const _))
    have e2 : Filter.Tendsto (fun n => Real.arccos (An n + Bn n * Real.cos α)) g (nhds lo) :=
      (Real.continuous_arccos.tendsto _).comp (hA'.add (hB.mul_const _))
    have main : ∀ᶠ n in (g : Filter ℕ), arcFrequency (P (m n)) α β * (((m n : ℕ) : ℝ) / n) ≤ arcFrequency (P n) α' β' + 1/(n:ℝ) := by
      filter_upwards [hg hbase, e1.eventually_lt_const (show hi < hi + η/2 by linarith),
        e2.eventually_const_lt (show lo - η/2 < lo by linarith)] with n hn h1 h2
      have hDn := hpos n (by omega)
      have hDm := hpos _ hn.1
      have hnest := D_nest w hw P hP (m n) n (by omega) hn.2.le
      have hcount := D_count w hw P hP (m n) n (by omega) hn.2
        (fun x => contractedAngle (P (m n)) x ∈ Set.Ioo α β) (fun x => contractedAngle (P n) x ∈ Set.Ioo α' β') (by
          intro a b x ha hb hax hxb
          have t1 : Real.cos β < 2 * (a - leastZero (P (m n))) / zeroSpan (P (m n)) - 1 := by
            by_contra hcon
            push Not at hcon
            have := Real.arccos_le_arccos hcon
            rw [Real.arccos_cos (by linarith) hβ] at this
            exact absurd ha.2 (not_lt.2 this)
          have t2 : 2 * (b - leastZero (P (m n))) / zeroSpan (P (m n)) - 1 < Real.cos α := by
            by_contra hcon
            push Not at hcon
            have := Real.arccos_le_arccos hcon
            rw [Real.arccos_cos hα (by linarith)] at this
            exact absurd hb.1 (not_lt.2 this)
          have conv : ∀ y, 2 * (y - leastZero (P n)) / zeroSpan (P n) - 1 =
              An n + Bn n * (2 * (y - leastZero (P (m n))) / zeroSpan (P (m n)) - 1) := by
            intro y
            simp only [hAn, hBn]
            field_simp
            rw [hspan, hspan]; ring
          have mono : ∀ y z, y < z → 2 * (y - leastZero (P n)) / zeroSpan (P n) - 1 < 2 * (z - leastZero (P n)) / zeroSpan (P n) - 1 := by
            intro y z hyz
            have : 2 * (y - leastZero (P n)) / zeroSpan (P n) < 2 * (z - leastZero (P n)) / zeroSpan (P n) := by gcongr
            linarith
          have s1 := mono _ _ hax
          have s2 := mono _ _ hxb
          have hBnn : 0 ≤ Bn n := by positivity
          have s3 : An n + Bn n * Real.cos β ≤ 2 * (a - leastZero (P n)) / zeroSpan (P n) - 1 := by
            rw [conv]; nlinarith
          have s4 : 2 * (b - leastZero (P n)) / zeroSpan (P n) - 1 ≤ An n + Bn n * Real.cos α := by
            rw [conv]; nlinarith
          have s5 : -1 ≤ 2 * (a - leastZero (P n)) / zeroSpan (P n) - 1 := by
            have : leastZero (P (m n)) ≤ a := by
              have c1 := Real.neg_one_le_cos β
              have : 0 < 2 * (a - leastZero (P (m n))) / zeroSpan (P (m n)) := by linarith
              rw [div_pos_iff_of_pos_right hDm] at this; linarith
            have : 0 ≤ 2 * (a - leastZero (P n)) / zeroSpan (P n) := div_nonneg (by linarith [hnest.1]) hDn.le
            linarith
          have s6 : 2 * (b - leastZero (P n)) / zeroSpan (P n) - 1 ≤ 1 := by
            have : b ≤ Cv (P (m n)) := by
              have c1 := Real.cos_le_one α
              have : 2 * (b - leastZero (P (m n))) / zeroSpan (P (m n)) < 2 := by linarith
              rw [div_lt_iff₀ hDm, hspan] at this; linarith
            have : 2 * (b - leastZero (P n)) / zeroSpan (P n) ≤ 2 := by
              rw [div_le_iff₀ hDn, hspan]; linarith [hnest.2]
            linarith
          have r1 : contractedAngle (P n) x < Real.pi := by
            unfold contractedAngle
            have := Real.arccos_lt_arccos (le_refl (-1:ℝ)) (lt_of_le_of_lt s5 s1) (by linarith)
            rwa [Real.arccos_neg_one] at this
          have r2 : 0 < contractedAngle (P n) x := by
            unfold contractedAngle
            rw [Real.arccos_pos]; linarith
          have r3 : contractedAngle (P n) x ≤ Real.arccos (An n + Bn n * Real.cos β) :=
            Real.arccos_le_arccos (by linarith)
          have r4 : Real.arccos (An n + Bn n * Real.cos α) ≤ contractedAngle (P n) x :=
            Real.arccos_le_arccos (by linarith)
          exact ⟨max_lt (by linarith) r2, lt_min (by linarith) r1⟩)
      have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hm0 : (0:ℝ) < ((m n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m n)
      unfold arcFrequency
      simp only [(hP _).2.1]
      rw [div_mul_div_cancel₀ hm0.ne', ← add_div]
      gcongr
      have h9 : ((((P (m n)).roots.filter (fun x => contractedAngle (P (m n)) x ∈ Set.Ioo α β)).card : ℕ) : ℝ) ≤
        ((((P n).roots.filter (fun x => contractedAngle (P n) x ∈ Set.Ioo α' β')).card + 1 : ℕ) : ℝ) := by exact_mod_cast hcount
      push_cast at h9
      convert h9
    have L := le_of_tendsto_of_tendsto ((l1.mul l3).mono_left hg) ((l2.add l4).mono_left hg) main
    have b1 : β' ≤ hi + η/2 := min_le_left _ _
    have b2 : lo - η/2 ≤ α' := le_max_left _ _
    rw [add_zero, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpi] at L
    linarith
  have hB1 : B = 1 := by
    by_contra hne
    have hlt : B < 1 := lt_of_le_of_ne (by linarith) hne
    by_cases hcase : A + B < 1
    · refine F_calc A B c hc hB0 hcase hAB2 ?_
      intro β h1 h2
      have := key 0 β le_rfl h1 h2
      simpa using this
    · refine F_calc (-A) B c hc hB0 (by linarith) (by linarith) ?_
      intro β h1 h2
      have := key (Real.pi - β) Real.pi (by linarith) (by linarith) le_rfl
      rw [Real.cos_pi_sub, Real.cos_pi] at this
      have e1 : A + B * -1 = -(-A + B) := by ring
      have e2 : A + B * -Real.cos β = -(-A + B * Real.cos β) := by ring
      rw [e1, e2, Real.arccos_neg, Real.arccos_neg] at this
      linarith
  rw [← hB1]; exact hB

def Std (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) : Prop :=
  IsWeight w ∧ 0 < X ∧ AntitoneOn w (Set.Ici X) ∧ AntitoneOn (fun x : ℝ => w (-x)) (Set.Ici X) ∧ IsMonicOrthogonal w P

theorem G_pos (w : ℝ → ℝ) (hw : IsWeight w) (x : ℝ) : 0 < w x := (hw.1.choose_spec x).1

theorem G_Dpos (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (n : ℕ) (hn : 2 ≤ n) : 0 < zeroSpan (P n) :=
  sub_pos.2 (D_lt w H.1 P H.2.2.2.2 n hn)

theorem G_Dmono (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) :
    zeroSpan (P m) ≤ zeroSpan (P n) := by
  have := D_nest w H.1 P H.2.2.2.2 m n hm hn
  exact sub_le_sub this.2 this.1

theorem G_growsq (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (Q : ℝ) (hQ : 0 < Q)
    (a b : ℝ) (hab : a < b) (h : ∀ x ∈ Set.Icc a b, (p.eval x)^2 ≤ Q) (e : ℝ) (he : 0 ≤ e) (x : ℝ)
    (hx : |2 * x - a - b| ≤ (1+e) * (b-a)) :
    (p.eval x)^2 ≤ Q * ((1 + e + √((1+e)^2-1))^d)^2 := by
  have := A_growth d p hp (√Q) (Real.sqrt_pos.2 hQ) a b hab (fun y hy => Real.abs_le_sqrt (h y hy)) e he x hx
  rw [← sq_abs]
  calc |p.eval x|^2 ≤ (√Q * (1 + e + √((1+e)^2-1))^d)^2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt hQ.le]

theorem G_growbig (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (Q : ℝ) (hQ : 0 < Q)
    (a b : ℝ) (hab : a < b) (h : ∀ x ∈ Set.Icc a b, (p.eval x)^2 ≤ Q) (t : ℝ) (ht : 1 ≤ t) (x : ℝ)
    (hx : |2 * x - a - b| ≤ t * (b-a)) :
    (p.eval x)^2 ≤ Q * (4*t^2)^d := by
  have := G_growsq d p hp Q hQ a b hab h (t-1) (by linarith) x (by rw [show 1 + (t-1) = t by ring]; exact hx)
  rw [show 1 + (t-1) = t by ring] at this
  refine this.trans ?_
  have h1 : √(t^2-1) ≤ t := by
    rw [Real.sqrt_le_left (by linarith)]; linarith
  have h2 : ((t + √(t^2-1))^d)^2 = ((t + √(t^2-1))^2)^d := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h2]
  have h0 := Real.sqrt_nonneg (t^2-1)
  gcongr
  nlinarith

theorem G_exp (r C : ℝ) (hr : 1 < r) : ∀ᶠ n : ℕ in Filter.atTop, C * ((n:ℝ)+1)^2 < r^n := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n:ℝ)^2 / r^n) Filter.atTop (nhds 0) := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have h2 : 0 < 1/(4*(|C|+1)) := by positivity
  filter_upwards [h1.eventually_lt_const h2, Filter.eventually_ge_atTop 1] with n hn hn1
  have h3 : 0 < r^n := by positivity
  rw [div_lt_div_iff₀ h3 (by positivity)] at hn
  have h4 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have h5 : ((n:ℝ)+1)^2 ≤ 4 * (n:ℝ)^2 := by nlinarith
  have h6 := le_abs_self C
  have h7 := abs_nonneg C
  calc C * ((n:ℝ)+1)^2 ≤ (|C|+1) * (4*(n:ℝ)^2) := by gcongr; linarith
    _ < _ := by linarith

theorem G_over (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (n : ℕ) (hn : 1 ≤ n) (z R κ s a b : ℝ)
    (hR : 0 < R) (hκ : 1 ≤ κ) (hab : a < b)
    (h1 : ∀ x, leastZero (P n) ≤ x → x ≤ Cv (P n) → |x - z| ≤ R) (h2 : ∃ x ∈ Set.Icc a b, κ * R ≤ |x - z|)
    (h3 : ∀ x, a < x → x < b → Real.exp (-s) ≤ w x) :
    (κ^2)^(n-1) ≤ 128 * Cint w 1 / (b-a) * n^2 * Real.exp s := by
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H
  obtain ⟨x, hx, hx2⟩ := h2
  have hd : ((Polynomial.X - Polynomial.C z)^(n-1) : Polynomial ℝ).natDegree = n - 1 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have e1 := D_sup w hw P hP n ((Polynomial.X - Polynomial.C z)^(n-1)) (by omega) (R^(n-1)) (by
    intro y hy1 hy2
    rw [Polynomial.eval_pow, abs_pow]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1 y hy1 hy2) _)
  have e2 := D_L2 w hw (n-1) _ hd.le a b s hab h3 x hx
  have hn' : (((n-1 : ℕ) : ℝ) + 1) = n := by exact_mod_cast Nat.sub_add_cancel hn
  rw [hn', Polynomial.eval_pow] at e2
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at e2
  have hL : 0 < b - a := by linarith
  have e3 : ((κ * R)^(n-1))^2 ≤ ((x - z)^(n-1))^2 := by
    rw [← sq_abs ((x-z)^(n-1)), abs_pow]
    gcongr
  have e4 : 128 * (n:ℝ)^2 / (b-a) * Real.exp s * Cint w (((Polynomial.X - Polynomial.C z)^(n-1))^2) ≤
      128 * (n:ℝ)^2 / (b-a) * Real.exp s * (Cint w 1 * (R^(n-1))^2) := by gcongr
  have e5 := e3.trans (e2.trans e4)
  have hRp : 0 < (R^(n-1))^2 := by positivity
  have e6 : (κ^2)^(n-1) * (R^(n-1))^2 ≤ (128 * Cint w 1 / (b-a) * n^2 * Real.exp s) * (R^(n-1))^2 := by
    calc _ = ((κ * R)^(n-1))^2 := by rw [mul_pow]; ring
      _ ≤ _ := e5
      _ = _ := by ring
  exact le_of_mul_le_mul_right e6 hRp

theorem G_Dtop (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) :
    Filter.Tendsto (fun n => zeroSpan (P n)) Filter.atTop Filter.atTop := by
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  rw [Filter.tendsto_atTop]
  intro R
  suffices h : ∃ n, 1 ≤ n ∧ R ≤ zeroSpan (P n) by
    obtain ⟨n, h1, h2⟩ := h
    filter_upwards [Filter.eventually_ge_atTop n] with k hk
    exact h2.trans (G_Dmono w X P H n k h1 hk)
  by_contra hcon
  push Not at hcon
  set T := |leastZero (P 1)| + |Cv (P 1)| + |R| + X with hT
  have a1 := abs_nonneg (leastZero (P 1))
  have a2 := abs_nonneg (Cv (P 1))
  have a3 := abs_nonneg R
  have hT0 : 0 < T := by linarith
  have key : ∀ n : ℕ, 1 ≤ n → ((2:ℝ)^2)^(n-1) ≤ 128 * Cint w 1 / (3*T-2*T) * n^2 * Real.exp (-Real.log (w (3*T))) := by
    intro n hn
    refine G_over w X P H n hn 0 T 2 _ (2*T) (3*T) hT0 (by norm_num) (by linarith) ?_ ⟨2*T, ⟨le_rfl, by linarith⟩, by
      rw [sub_zero]; exact le_abs_self _⟩ ?_
    · intro x h1 h2
      have h3 := D_nest w hw P hP 1 n le_rfl hn
      have h4 := hcon n hn
      have h5 : zeroSpan (P n) = Cv (P n) - leastZero (P n) := rfl
      have b1 := abs_le.1 (le_refl |leastZero (P 1)|)
      have b2 := abs_le.1 (le_refl |Cv (P 1)|)
      have b3 := le_abs_self R
      rw [sub_zero, abs_le]
      constructor
      · linarith
      · linarith [(C_ends w hw P hP 1 le_rfl).2.2 _ (C_ends w hw P hP 1 le_rfl).1]
    · intro x h1 h2
      rw [neg_neg, Real.exp_log (G_pos w hw _)]
      exact hpos (show X ≤ x by linarith) (show X ≤ 3*T by linarith) h2.le
  obtain ⟨n, hn⟩ := (G_exp ((2:ℝ)^2) (128 * Cint w 1 / (3*T-2*T) * Real.exp (-Real.log (w (3*T)))) (by norm_num)).exists
  have := key (n+1) (by omega)
  rw [Nat.add_sub_cancel] at this
  push_cast at this
  nlinarith

theorem G_conc (w : ℝ → ℝ) (hw : IsWeight w) (q : Polynomial ℝ) (r h S : ℝ) (hh : 0 < h) (hS : 0 ≤ S)
    (hb : ∀ x, |x - r| ≤ h → (q.eval x)^2 * w x ≤ S) :
    Cint w (q^2) ≤ (h^2)⁻¹ * Cint w ((Polynomial.X - Polynomial.C r)^2 * q^2) + 2 * h * S := by
  have hi1 := C_integrable w hw (q^2)
  have hi2 := (C_integrable w hw ((Polynomial.X - Polynomial.C r)^2 * q^2)).const_mul (h^2)⁻¹
  have hi3 : MeasureTheory.Integrable (Set.indicator (Set.Icc (r-h) (r+h)) (fun _ => S)) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact MeasureTheory.integrableOn_const (by simp)
  have e3 : ∫ x, Set.indicator (Set.Icc (r-h) (r+h)) (fun _ => S) x = 2 * h * S := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  unfold Cint
  rw [← e3, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hi2 hi3]
  apply MeasureTheory.integral_mono hi1 (hi2.add hi3)
  intro x
  have hwx := G_pos w hw x
  simp only [Pi.add_apply, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hnn : 0 ≤ (q.eval x)^2 * w x := by positivity
  by_cases hx : |x - r| ≤ h
  · have : x ∈ Set.Icc (r-h) (r+h) := by have := abs_le.1 hx; constructor <;> linarith
    rw [Set.indicator_of_mem this]
    have h1 := hb x hx
    have h2 : 0 ≤ (h^2)⁻¹ * ((x-r)^2 * (q.eval x)^2 * w x) := by positivity
    linarith
  · have h0 : 0 ≤ Set.indicator (Set.Icc (r-h) (r+h)) (fun _ => S) x := Set.indicator_nonneg (fun _ _ => hS) _
    push Not at hx
    have h1 : h^2 ≤ (x-r)^2 := by rw [← sq_abs (x-r)]; gcongr
    have h2 : 1 ≤ (h^2)⁻¹ * (x-r)^2 := by rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    have h3 : (h^2)⁻¹ * ((x-r)^2 * (q.eval x)^2 * w x) = ((h^2)⁻¹ * (x-r)^2) * ((q.eval x)^2 * w x) := by ring
    rw [h3]
    nlinarith

theorem G_half (P : ℕ → Polynomial ℝ) (hS : SlowlyVaryingSpans P) :
    Filter.Tendsto (fun n : ℕ => zeroSpan (P (n/2)) / zeroSpan (P n)) Filter.atTop (nhds 1) := by
  have := hS (1/2) (by norm_num)
  refine this.congr fun n => ?_
  have : ⌊(1/2:ℝ) * (n:ℝ)⌋₊ = n/2 := by
    have h := Nat.floor_div_eq_div (K := ℝ) n 2
    rw [← h]; congr 1; push_cast; ring
  rw [this]

theorem G_mul (P : ℕ → Polynomial ℝ) (hS : SlowlyVaryingSpans P) (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ => zeroSpan (P (k*n)) / zeroSpan (P n)) Filter.atTop (nhds 1) := by
  have := hS k (by exact_mod_cast hk)
  refine this.congr fun n => ?_
  have : ⌊(k:ℝ) * (n:ℝ)⌋₊ = k*n := by rw [← Nat.cast_mul, Nat.floor_natCast]
  rw [this]

theorem G_succ (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hS : SlowlyVaryingSpans P) :
    Filter.Tendsto (fun n : ℕ => zeroSpan (P (n+1)) / zeroSpan (P n)) Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (G_mul P hS 2 (by norm_num)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [le_div_iff₀ (G_Dpos w X P H n hn), one_mul]
    exact G_Dmono w X P H _ _ (by omega) (by omega)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have := G_Dpos w X P H n hn
    have := G_Dmono w X P H (n+1) (2*n) (by omega) (by omega)
    gcongr

theorem K_step (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1/4)
    (n : ℕ) (hn : 2 ≤ n) (a b t w0 r : ℝ) (hw0 : 0 < w0) (hab : b - a = zeroSpan (P n) / 10)
    (ha : leastZero (P n) ≤ a) (hb : b ≤ Cv (P n))
    (hlow : ∀ x, a < x → x < b → Real.exp (-t) ≤ w x)
    (hr : r = leastZero (P n) ∨ r = Cv (P n))
    (hvar : zeroSpan (P (n+1)) * (zeroSpan (P (n+1)) - zeroSpan (P n)) ≤ δ^2/8 * (zeroSpan (P n))^2)
    (hwin : ∀ y, |y - r| ≤ δ * zeroSpan (P n) / 2 → w y ≤ w0) :
    Real.exp (-t - Real.log 65536000 * n) ≤ w0 := by
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  have hD := G_Dpos w X P H n hn
  set D := zeroSpan (P n) with hDdef
  have hDe : D = Cv (P n) - leastZero (P n) := rfl
  have hD' : zeroSpan (P (n+1)) = Cv (P (n+1)) - leastZero (P (n+1)) := rfl
  obtain ⟨hu, hv, -⟩ := C_ends w hw P hP n (by omega)
  have hst := D_step w hw P hP n (by omega)
  have hr' : r ∈ (P n).roots := by rcases hr with h | h <;> rw [h] <;> assumption
  have hrI : leastZero (P n) ≤ r ∧ r ≤ Cv (P n) := by rcases hr with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨q, hq1, hq2, hq3⟩ := D_var w hw P hP n (by omega) r hr'
  have hvar2 : (Cv (P (n+1)) - r) * (r - leastZero (P (n+1))) ≤ δ^2/8 * D^2 := by
    refine le_trans ?_ hvar
    rw [hD', hDe]
    rcases hr with h | h
    · rw [h]
      apply mul_le_mul <;> linarith [hst.1, hst.2]
    · rw [h, mul_comm]
      apply mul_le_mul <;> linarith [hst.1, hst.2]
  set N := Cint w (q^2) with hN
  set Q := 128 * ((n:ℝ)+1)^2 / (b-a) * Real.exp t * N with hQ
  have hba : 0 < b - a := by rw [hab]; positivity
  have hQ0 : 0 < Q := by positivity
  have hsup : ∀ x ∈ Set.Icc a b, (q.eval x)^2 ≤ Q := fun x hx => D_L2 w hw n q (by omega) a b t (by linarith) hlow x hx
  have hsup2 : ∀ x, |x - r| ≤ δ * D / 2 → (q.eval x)^2 ≤ Q * 6400^n := by
    intro x hx
    have := G_growbig n q (by omega) Q hQ0 a b (by linarith) hsup 40 (by norm_num) x (by
      rw [hab]
      have h1 := abs_le.1 hx
      have h2 : δ * D ≤ D := by nlinarith
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, hrI.1, hrI.2])
    norm_num at this
    exact this
  have hc := G_conc w hw q r (δ*D/2) (Q * 6400^n * w0) (by positivity) (by positivity) (by
    intro x hx
    have := G_pos w hw x
    exact mul_le_mul (hsup2 x hx) (hwin x hx) this.le (by positivity))
  have h1 : ((δ*D/2)^2)⁻¹ * Cint w ((Polynomial.X - Polynomial.C r)^2 * q^2) ≤ N/2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ δ^2/8 * D^2 * N := hq3.trans (by gcongr)
      _ = _ := by ring
  have h2 : N/2 ≤ 2 * (δ*D/2) * (Q * 6400^n * w0) := by linarith
  have h3 : 2 * (δ*D/2) * (Q * 6400^n * w0) = N * (1280 * δ * ((n:ℝ)+1)^2 * 6400^n * Real.exp t * w0) := by
    rw [hQ, hab]; field_simp; ring
  rw [h3] at h2
  have h4 : 1/2 ≤ 1280 * δ * ((n:ℝ)+1)^2 * 6400^n * Real.exp t * w0 := by
    have : N * (1/2) ≤ N * (1280 * δ * ((n:ℝ)+1)^2 * 6400^n * Real.exp t * w0) := by linarith
    exact le_of_mul_le_mul_left this hq2
  have h5 : ((n:ℝ)+1)^2 ≤ 4^n := by
    have : ((n:ℝ)+1) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    calc ((n:ℝ)+1)^2 ≤ (2^n)^2 := by gcongr
      _ = 4^n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h6 : (2560:ℝ) ≤ 2560^n := by
    calc (2560:ℝ) = 2560^1 := by norm_num
      _ ≤ 2560^n := pow_le_pow_right₀ (by norm_num) (by omega)
  have h7 : 1 ≤ (65536000:ℝ)^n * Real.exp t * w0 := by
    have e : (65536000:ℝ)^n = 2560^n * 4^n * 6400^n := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [e]
    calc (1:ℝ) ≤ 2 * (1280 * δ * ((n:ℝ)+1)^2 * 6400^n * Real.exp t * w0) := by linarith
      _ = (2560 * δ) * ((n:ℝ)+1)^2 * 6400^n * Real.exp t * w0 := by ring
      _ ≤ 2560^n * 4^n * 6400^n * Real.exp t * w0 := by
        gcongr
        nlinarith
  have h8 : Real.exp (-t - Real.log 65536000 * n) = (Real.exp t)⁻¹ * ((65536000:ℝ)^n)⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h8, ← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

theorem K_lin (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hS : SlowlyVaryingSpans P)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∀ x, leastZero (P n) + δ * zeroSpan (P n) ≤ x →
      x ≤ Cv (P n) - δ * zeroSpan (P n) → X ≤ |x| → Real.exp (-(C*n)) ≤ w x := by
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  have ev1 := (G_half P hS).eventually_const_lt (show (9/10:ℝ) < 1 by norm_num)
  have ev2 : ∀ᶠ n : ℕ in Filter.atTop, zeroSpan (P (n+1)) / zeroSpan (P n) * (zeroSpan (P (n+1)) / zeroSpan (P n) - 1) < δ^2/8 := by
    have h1 := G_succ w X P H hS
    have h2 := h1.mul (h1.sub_const 1)
    rw [sub_self, mul_zero] at h2
    exact h2.eventually_lt_const (by positivity)
  have ev3 := (G_Dtop w X P H).eventually_ge_atTop (100 * X)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and (ev3.and (Filter.eventually_ge_atTop 4))))
  set N1 := N0 + 4 with hN1
  set T := |leastZero (P (2*N1+1))| + |Cv (P (2*N1+1))| + X with hT
  have a1 := abs_nonneg (leastZero (P (2*N1+1)))
  have a2 := abs_nonneg (Cv (P (2*N1+1)))
  set ω := min (w T) (w (-T)) with hω
  have hω0 : 0 < ω := lt_min (G_pos w hw _) (G_pos w hw _)
  have hL : 0 < Real.log 65536000 := Real.log_pos (by norm_num)
  refine ⟨max (2 * Real.log 65536000) (|Real.log ω|), lt_max_of_lt_left (by positivity), N1, ?_⟩
  set C := max (2 * Real.log 65536000) (|Real.log ω|) with hC
  have hC0 : 0 < C := lt_max_of_lt_left (by positivity)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn x hx1 hx2 hxX
  have hDn := G_Dpos w X P H n (by omega)
  have hDe : zeroSpan (P n) = Cv (P n) - leastZero (P n) := rfl
  by_cases hsmall : n ≤ 2 * N1 + 1
  · have hnest := D_nest w hw P hP n (2*N1+1) (by omega) hsmall
    have b1 := abs_le.1 (le_refl |leastZero (P (2*N1+1))|)
    have b2 := abs_le.1 (le_refl |Cv (P (2*N1+1))|)
    have hpd : 0 < δ * zeroSpan (P n) := by positivity
    have hωx : ω ≤ w x := by
      rcases le_abs.1 hxX with h | h
      · exact (min_le_left _ _).trans (hpos (show X ≤ x from h) (show X ≤ T by linarith) (by linarith [hnest.2]))
      · have := hneg (show X ≤ -x from h) (show X ≤ T by linarith) (by linarith [hnest.1])
        simp only [neg_neg] at this
        exact (min_le_right _ _).trans this
    refine le_trans ?_ hωx
    rw [← Real.exp_log hω0]
    apply Real.exp_le_exp.2
    have h1 : |Real.log ω| ≤ C := le_max_right _ _
    have h2 := neg_abs_le (Real.log ω)
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  · push Not at hsmall
    obtain ⟨c1, c2, c3, c4⟩ := hN0 n (by omega)
    have hm1 : N1 ≤ n/2 := by omega
    have ihm := ih (n/2) (by omega) hm1
    have hDm := G_Dpos w X P H (n/2) (by omega)
    have hDme : zeroSpan (P (n/2)) = Cv (P (n/2)) - leastZero (P (n/2)) := rfl
    rw [lt_div_iff₀ hDn] at c1
    have hnest := D_nest w hw P hP (n/2) n (by omega) (by omega)
    set D := zeroSpan (P n) with hD
    set D' := zeroSpan (P (n/2)) with hD'
    have hδD : δ * D' ≤ D'/4 := by nlinarith
    have hδD0 : 0 < δ * D' := by positivity
    -- interval
    obtain ⟨a, b, hab, ha, hb, hlow⟩ : ∃ a b : ℝ, b - a = D/10 ∧ leastZero (P n) ≤ a ∧ b ≤ Cv (P n) ∧
        ∀ y, a < y → y < b → Real.exp (-(C*((n/2:ℕ):ℝ))) ≤ w y := by
      by_cases hside : D/10 + X ≤ Cv (P (n/2)) - δ * D'
      · refine ⟨Cv (P (n/2)) - δ * D' - D/10, Cv (P (n/2)) - δ * D', by ring, by linarith [hnest.1, hnest.2], by linarith [hnest.2], ?_⟩
        intro y h1 h2
        exact ihm y (by linarith) h2.le (by rw [abs_of_nonneg (by linarith)]; linarith)
      · push Not at hside
        refine ⟨leastZero (P (n/2)) + δ * D', leastZero (P (n/2)) + δ * D' + D/10, by ring, by linarith [hnest.1], by linarith [hnest.1, hnest.2], ?_⟩
        intro y h1 h2
        have : y ≤ -X := by linarith
        exact ihm y h1.le (by linarith) (by rw [abs_of_nonpos (by linarith)]; linarith)
    have hvar : zeroSpan (P (n+1)) * (zeroSpan (P (n+1)) - D) ≤ δ^2/8 * D^2 := by
      have : zeroSpan (P (n+1)) * (zeroSpan (P (n+1)) - D) = (zeroSpan (P (n+1)) / D * (zeroSpan (P (n+1)) / D - 1)) * D^2 := by
        field_simp
      rw [this]; gcongr
    have hfin : Real.exp (-(C*((n/2:ℕ):ℝ)) - Real.log 65536000 * n) ≤ w x := by
      rcases le_abs.1 hxX with h | h
      · refine K_step w X P H δ hδ hδ1 n (by omega) a b _ (w x) (Cv (P n)) (G_pos w hw x) hab ha hb hlow (Or.inr rfl) hvar ?_
        intro y hy
        have := abs_le.1 hy
        have hxy : x ≤ y := by
          have : 0 < δ * D := by positivity
          linarith
        exact hpos (show X ≤ x from h) (show X ≤ y by linarith) hxy
      · refine K_step w X P H δ hδ hδ1 n (by omega) a b _ (w x) (leastZero (P n)) (G_pos w hw x) hab ha hb hlow (Or.inl rfl) hvar ?_
        intro y hy
        have := abs_le.1 hy
        have hxy : y ≤ x := by
          have : 0 < δ * D := by positivity
          linarith
        have := hneg (show X ≤ -x from h) (show X ≤ -y by linarith) (by linarith)
        simpa using this
    refine le_trans (Real.exp_le_exp.2 ?_) hfin
    have h1 : 2 * Real.log 65536000 ≤ C := le_max_left _ _
    have h2 : (((n/2:ℕ):ℝ)) ≤ n/2 := Nat.cast_div_le
    have h3 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

theorem K_facts (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) :
    (∀ x, 0 < w x) ∧ MeasureTheory.Integrable w ∧ (∀ x, 0 < (fun x => w (-x)) x) ∧
    MeasureTheory.Integrable (fun x => w (-x)) := by
  have h1 : MeasureTheory.Integrable w := by simpa using H.1.2 0
  exact ⟨G_pos w H.1, h1, fun x => G_pos w H.1 (-x), h1.comp_neg⟩

theorem K_low (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hS : SlowlyVaryingSpans P)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1/4) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 - 3 * δ ≤ levelWidth w X (s*n) / zeroSpan (P n) := by
  obtain ⟨C, hC, N0, hN0⟩ := K_lin w X P H hS δ hδ hδ1
  obtain ⟨f1, f2, f3, f4⟩ := K_facts w X P H
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  have hc : 0 < s / C := by positivity
  have hk : Filter.Tendsto (fun n : ℕ => ⌊s/C * (n:ℝ)⌋₊) Filter.atTop Filter.atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hsn : Filter.Tendsto (fun n : ℕ => s * (n:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hs
  have g1 := (E_top X w f1 f2 hpos).comp hsn
  have g2 := (E_top X _ f3 f4 hneg).comp hsn
  filter_upwards [(hS _ hc).eventually_const_lt (show 1 - δ < 1 by linarith), hk.eventually_ge_atTop N0, hk.eventually_ge_atTop 2,
    g1.eventually_ge_atTop X, g2.eventually_ge_atTop X, Filter.eventually_ge_atTop 2] with n h1 h2 h3 h4 h5 h6
  have hDn := G_Dpos w X P H n h6
  set m := ⌊s/C * (n:ℝ)⌋₊ with hm
  have hDm := G_Dpos w X P H m h3
  have hDme : zeroSpan (P m) = Cv (P m) - leastZero (P m) := rfl
  rw [lt_div_iff₀ hDn] at h1
  rw [le_div_iff₀ hDn]
  have hexp : Real.exp (-(s*n)) ≤ Real.exp (-(C*m)) := by
    apply Real.exp_le_exp.2
    have := Nat.floor_le (show 0 ≤ s/C * (n:ℝ) by positivity)
    rw [← hm] at this
    have h7 : C * (m:ℝ) ≤ C * (s/C*n) := by gcongr
    have h8 : C * (s/C*n) = s * n := by field_simp
    linarith
  have hx := hN0 m h2
  simp only [Function.comp] at h4 h5
  have hδD : δ * zeroSpan (P m) ≤ zeroSpan (P m)/4 := by nlinarith
  have r1 : Cv (P m) - δ * zeroSpan (P m) ≤ Eb X w (s*n) := by
    by_cases h : X ≤ Cv (P m) - δ * zeroSpan (P m)
    · exact E_le X w f1 f2 hpos _ _ h (hexp.trans (hx _ (by linarith) le_rfl (h.trans (le_abs_self _))))
    · linarith
  have r2 : -(leastZero (P m) + δ * zeroSpan (P m)) ≤ Eb X (fun x => w (-x)) (s*n) := by
    by_cases h : X ≤ -(leastZero (P m) + δ * zeroSpan (P m))
    · refine E_le X _ f3 f4 hneg _ _ h (hexp.trans ?_)
      simp only [neg_neg]
      exact hx _ le_rfl (by linarith) (h.trans (neg_le_abs _))
    · linarith
  have e : levelWidth w X (s*n) = Eb X (fun x => w (-x)) (s*n) + Eb X w (s*n) := rfl
  rw [e]
  have e9 : (1-2*δ)*((1-δ)*zeroSpan (P n)) ≤ (1-2*δ)*zeroSpan (P m) := mul_le_mul_of_nonneg_left h1.le (by linarith)
  have e10 : (1-3*δ)*zeroSpan (P n) ≤ (1-2*δ)*((1-δ)*zeroSpan (P n)) := by nlinarith [mul_pos (mul_pos hδ hδ) hDn]
  linarith

theorem K_up (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hS : SlowlyVaryingSpans P)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1/4) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in Filter.atTop, levelWidth w X (s*n) / zeroSpan (P n) ≤ 1 + 4 * δ := by
  obtain ⟨f1, f2, f3, f4⟩ := K_facts w X P H
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  set l := Real.log (1+δ) with hl
  have hl0 : 0 < l := Real.log_pos (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (s / l)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  rw [div_lt_iff₀ hl0] at hk
  have hkn : Filter.Tendsto (fun n : ℕ => k * n) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun n => ?_) Filter.tendsto_id
    exact Nat.le_mul_of_pos_left n (by omega)
  have hM : 0 ≤ Cint w 1 := C_nonneg w hw 1 (by simp)
  have ev := hkn.eventually (G_exp (1+δ) (128 * Cint w 1 * (1+δ)^2) (by linarith))
  have evT := ((G_Dtop w X P H).comp hkn).eventually_ge_atTop (2/δ + (X + |leastZero (P 1)| + |Cv (P 1)|) * (2/δ))
  filter_upwards [ev, evT, (G_mul P hS k hk1).eventually_lt_const (show (1:ℝ) < 1 + δ/2 by linarith), Filter.eventually_ge_atTop 2] with n h1 h2 h3 h4
  have hDn := G_Dpos w X P H n h4
  have hNge : 2 ≤ k * n := le_trans h4 (Nat.le_mul_of_pos_left n (by omega))
  have hDN := G_Dpos w X P H (k*n) hNge
  set N := k * n with hN
  simp only [Function.comp] at h2
  set D := zeroSpan (P N) with hD
  have hDe : D = Cv (P N) - leastZero (P N) := rfl
  have a1 := abs_nonneg (leastZero (P 1))
  have a2 := abs_nonneg (Cv (P 1))
  have q1 : 2 + 2 * (X + |leastZero (P 1)| + |Cv (P 1)|) ≤ δ * D := by
    have : δ * (2/δ + (X + |leastZero (P 1)| + |Cv (P 1)|) * (2/δ)) = 2 + 2 * (X + |leastZero (P 1)| + |Cv (P 1)|) := by field_simp
    rw [← this]; gcongr
  have hnest := D_nest w hw P hP 1 N le_rfl (by omega)
  have b1 := abs_le.1 (le_refl |leastZero (P 1)|)
  have b2 := abs_le.1 (le_refl |Cv (P 1)|)
  have hno : ∀ a b : ℝ, b - a = δ * D / 2 → (∃ x ∈ Set.Icc a b, (1+δ) * (D/2) ≤ |x - (leastZero (P N) + Cv (P N))/2|) →
      (∀ x, a < x → x < b → Real.exp (-(s*n)) ≤ w x) → False := by
    intro a b hab hx hwx
    have := G_over w X P H N (by omega) ((leastZero (P N) + Cv (P N))/2) (D/2) (1+δ) (s*n) a b (by positivity) (by linarith)
      (by nlinarith) (by
        intro x h5 h6
        rw [abs_le]; constructor <;> linarith) hx hwx
    have e1 : Real.exp (s*n) ≤ (1+δ)^N := by
      have : (1+δ)^N = Real.exp (N * l) := by rw [Real.exp_nat_mul, hl, Real.exp_log (by linarith)]
      rw [this]; apply Real.exp_le_exp.2
      rw [hN]; push_cast
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have e2 : 128 * Cint w 1 / (b-a) * (N:ℝ)^2 * Real.exp (s*n) ≤ 128 * Cint w 1 * ((N:ℝ)+1)^2 * (1+δ)^N := by
      have : 128 * Cint w 1 / (b-a) ≤ 128 * Cint w 1 := div_le_self (by positivity) (by rw [hab]; linarith)
      gcongr
      linarith
    have e3 : ((1+δ)^2)^(N-1) * (1+δ)^2 = (1+δ)^N * (1+δ)^N := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ← pow_mul, ← pow_add]; congr 1; ring
    have e4 : (1+δ)^N * (1+δ)^N ≤ (128 * Cint w 1 * (1+δ)^2 * ((N:ℝ)+1)^2) * (1+δ)^N := by
      rw [← e3]
      calc _ ≤ (128 * Cint w 1 * ((N:ℝ)+1)^2 * (1+δ)^N) * (1+δ)^2 := by
            gcongr; exact this.trans e2
        _ = _ := by ring
    have e5 := le_of_mul_le_mul_right e4 (by positivity)
    linarith
  have r1 : Eb X w (s*n) ≤ Cv (P N) + δ * D := by
    by_contra h
    push Not at h
    refine hno (Cv (P N) + δ * D/2) (Cv (P N) + δ * D) (by ring) ⟨Cv (P N) + δ * D, ⟨by linarith, le_rfl⟩, ?_⟩ ?_
    · refine le_trans ?_ (le_abs_self _)
      linarith
    · intro x h5 h6
      exact E_low X hX w hpos _ _ (by linarith) (by linarith)
  have r2 : Eb X (fun x => w (-x)) (s*n) ≤ -leastZero (P N) + δ * D := by
    by_contra h
    push Not at h
    refine hno (leastZero (P N) - δ * D) (leastZero (P N) - δ * D/2) (by ring) ⟨leastZero (P N) - δ * D, ⟨le_rfl, by linarith⟩, ?_⟩ ?_
    · refine le_trans ?_ (neg_le_abs _)
      linarith
    · intro x h5 h6
      have := E_low X hX _ hneg (s*n) (-x) (by linarith) (by linarith)
      simpa using this
  have e : levelWidth w X (s*n) = Eb X (fun x => w (-x)) (s*n) + Eb X w (s*n) := rfl
  rw [div_lt_iff₀ hDn] at h3
  rw [e, div_le_iff₀ hDn]
  have e6 : (1+2*δ) * D ≤ (1+2*δ) * ((1+δ/2) * zeroSpan (P n)) := by gcongr
  have e7 : (1+2*δ) * (1+δ/2) ≤ 1 + 4 * δ := by nlinarith
  have e8 := mul_le_mul_of_nonneg_right e7 hDn.le
  nlinarith

theorem K_lim (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hS : SlowlyVaryingSpans P)
    (s : ℝ) (hs : 0 < s) :
    Filter.Tendsto (fun n : ℕ => levelWidth w X (s*n) / zeroSpan (P n)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  set δ := min (ε/8) (1/8) with hδ
  have h1 : 0 < δ := by positivity
  have h2 : δ ≤ ε/8 := min_le_left _ _
  have h3 : δ ≤ 1/8 := min_le_right _ _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((K_low w X P H hS δ h1 (by linarith) s hs).and (K_up w X P H hS δ h1 (by linarith) s hs))
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [this.1, this.2]

theorem K_Wmono (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (s t : ℝ) (h : s ≤ t) :
    levelWidth w X s ≤ levelWidth w X t := by
  obtain ⟨f1, f2, f3, f4⟩ := K_facts w X P H
  exact add_le_add (E_mono X H.2.1 _ f3 f4 H.2.2.2.1 s t h) (E_mono X H.2.1 _ f1 f2 H.2.2.1 s t h)

theorem K_main (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hS : SlowlyVaryingSpans P) :
    SlowlyVaryingWidths w X := by
  have hfl : Filter.Tendsto (fun t : ℝ => ⌊t⌋₊) Filter.atTop Filter.atTop := tendsto_nat_floor_atTop
  have key : ∀ c : ℝ, 0 < c → Filter.Tendsto (fun t : ℝ => levelWidth w X (c*t) / zeroSpan (P ⌊t⌋₊)) Filter.atTop (nhds 1) := by
    intro c hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((K_lim w X P H hS c hc).comp hfl) ((K_lim w X P H hS (2*c) (by positivity)).comp hfl) ?_ ?_
    · filter_upwards [hfl.eventually_ge_atTop 2, Filter.eventually_ge_atTop 0] with t ht ht0
      have := G_Dpos w X P H _ ht
      simp only [Function.comp]
      have h2 := Nat.floor_le ht0
      have := K_Wmono w X P H (c * ⌊t⌋₊) (c*t) (by gcongr)
      gcongr
    · filter_upwards [hfl.eventually_ge_atTop 2, Filter.eventually_ge_atTop 0] with t ht ht0
      have := G_Dpos w X P H _ ht
      simp only [Function.comp]
      have h2 := Nat.lt_floor_add_one t
      have h3 : (2:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast ht
      have := K_Wmono w X P H (c*t) (2 * c * ⌊t⌋₊) (by nlinarith)
      gcongr
  intro c hc
  have h1 := (key c hc).div (key 1 one_pos) one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hfl.eventually_ge_atTop 2] with t ht
  have := G_Dpos w X P H _ ht
  simp only [Pi.div_apply, one_mul]
  rw [div_div_div_cancel_right₀ this.ne']

theorem L_e (η : ℝ) (hη : 1 < η) : ∃ e : ℝ, 0 < e ∧ (1 + e + √((1+e)^2-1))^2 ≤ η := by
  have hc : Continuous (fun e : ℝ => (1 + e + √((1+e)^2-1))^2) := by fun_prop
  have h1 := (hc.tendsto 0).eventually_lt_const (show (1 + (0:ℝ) + √((1+0)^2-1))^2 < η by norm_num; exact hη)
  have h2 := (h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))
  obtain ⟨e, he1, he2⟩ := h2.exists
  exact ⟨e, he2, he1.le⟩

theorem L_exp (C ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop, C * ((n:ℝ)+1)^2 ≤ Real.exp (ε * n) := by
  filter_upwards [G_exp (Real.exp ε) C (Real.one_lt_exp_iff.2 hε)] with n hn
  rw [mul_comm ε, Real.exp_nat_mul]; exact hn.le

theorem L_exp1 (C ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop, C ≤ Real.exp (ε * n) := by
  filter_upwards [L_exp |C| ε hε] with n hn
  refine le_trans ?_ hn
  have h1 := le_abs_self C
  have h2 := abs_nonneg C
  have h3 : (1:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

theorem L_ntop (s : ℝ) (hs : 0 < s) : Filter.Tendsto (fun n : ℕ => s * (n:ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop hs

theorem L_sup (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : Polynomial ℝ, p.natDegree ≤ n → ∀ x, -Eb X (fun x => w (-x)) (s*n) ≤ x →
      x ≤ Eb X w (s*n) → (p.eval x)^2 ≤ Real.exp (s*n + ε*n) * Cint w (p^2) := by
  obtain ⟨f1, f2, f3, f4⟩ := K_facts w X P H
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  obtain ⟨e, he, he2⟩ := L_e (Real.exp (ε/2)) (Real.one_lt_exp_iff.2 (by positivity))
  have g1 := (E_top X w f1 f2 hpos).comp (L_ntop s hs)
  have g2 := (E_top X _ f3 f4 hneg).comp (L_ntop s hs)
  filter_upwards [L_exp 128 (ε/2) (by positivity), g1.eventually_ge_atTop (X + 1 + 4*X/e), g2.eventually_ge_atTop (X+1)] with n h1 h2 h3
  simp only [Function.comp] at h2 h3
  intro p hp x hx1 hx2
  by_cases hp0 : p = 0
  · rw [hp0]; simp [Cint]
  have hN : 0 < Cint w (p^2) := C_pos w hw _ (by intro x; rw [Polynomial.eval_pow]; positivity) (pow_ne_zero _ hp0)
  set A := Eb X w (s*n) with hA
  set B := Eb X (fun x => w (-x)) (s*n) with hB
  set N := Cint w (p^2) with hN'
  have hXe : 0 < 4*X/e := by positivity
  set Q := 128 * ((n:ℝ)+1)^2 * Real.exp (s*n) * N with hQ
  have hQ0 : 0 < Q := by positivity
  have red : ∀ L : ℝ, 1 ≤ L → 128 * ((n:ℝ)+1)^2 / L * Real.exp (s*n) * N ≤ Q := by
    intro L hL
    rw [hQ]; gcongr; exact div_le_self (by positivity) hL
  have hright : ∀ y ∈ Set.Icc X A, (p.eval y)^2 ≤ Q := fun y hy =>
    (D_L2 w hw n p hp X A (s*n) (by linarith) (fun z h5 h6 => E_low X hX w hpos _ _ h5.le h6) y hy).trans (red _ (by linarith))
  have hleft : ∀ y ∈ Set.Icc (-B) (-X), (p.eval y)^2 ≤ Q := fun y hy =>
    (D_L2 w hw n p hp (-B) (-X) (s*n) (by linarith) (fun z h5 h6 => by
      have := E_low X hX _ hneg (s*n) (-z) (by linarith) (by linarith)
      simpa using this) y hy).trans (red _ (by linarith))
  have hQb : Q ≤ Real.exp (s*n + ε/2*n) * N := by
    rw [hQ, Real.exp_add, mul_comm (Real.exp (s*n)) (Real.exp _)]; gcongr
  have hQb2 : Real.exp (s*n + ε/2*n) * N ≤ Real.exp (s*n + ε*n) * N := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    gcongr; linarith
  by_cases c1 : X ≤ x
  · exact (hright x ⟨c1, hx2⟩).trans (hQb.trans hQb2)
  by_cases c2 : x ≤ -X
  · exact (hleft x ⟨hx1, c2⟩).trans (hQb.trans hQb2)
  push Not at c1 c2
  have h5 : 4*X ≤ e * (A - X) := by
    have : 4*X/e ≤ A - X := by linarith
    rw [div_le_iff₀ he] at this; linarith
  refine (G_growsq n p hp Q hQ0 X A (by linarith) hright e he.le x (by rw [abs_le]; constructor <;> nlinarith)).trans ?_
  have h6 : ((1 + e + √((1+e)^2-1))^n)^2 ≤ Real.exp (ε/2*n) := by
    rw [← pow_mul, mul_comm n 2, pow_mul, mul_comm (ε/2), Real.exp_nat_mul]
    gcongr
  calc _ ≤ (Real.exp (s*n + ε/2*n) * N) * Real.exp (ε/2*n) := by gcongr
    _ = _ := by
      rw [show s*(n:ℝ) + ε*n = (s*n + ε/2*n) + ε/2*n by ring, Real.exp_add (s*n + ε/2*n)]; ring

theorem L_Wtop (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) :
    Filter.Tendsto (levelWidth w X) Filter.atTop Filter.atTop := by
  obtain ⟨f1, f2, f3, f4⟩ := K_facts w X P H
  exact (E_top X _ f3 f4 H.2.2.2.1).atTop_add_atTop (E_top X w f1 f2 H.2.2.1)

theorem L_Wgrow (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hW : SlowlyVaryingWidths w X) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → 1 ≤ levelWidth w X t ∧ ∀ l, 1 ≤ l → levelWidth w X (l*t) ≤ 2 * l * levelWidth w X t := by
  have h1 := (hW 2 (by norm_num)).eventually_lt_const (show (1:ℝ) < 2 by norm_num)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h1.and ((L_Wtop w X P H).eventually_ge_atTop 1))
  refine ⟨max T 1, by positivity, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have htT : T ≤ t := (le_max_left _ _).trans ht
  refine ⟨(hT t htT).2, ?_⟩
  have hpow : ∀ j : ℕ, levelWidth w X (2^j * t) ≤ 2^j * levelWidth w X t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 : T ≤ 2^j * t := by
        have : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
        nlinarith
      obtain ⟨h3, h4⟩ := hT _ h2
      rw [div_lt_iff₀ (by linarith)] at h3
      rw [pow_succ, mul_comm (2^j:ℝ) 2, mul_assoc, mul_assoc]
      linarith
  intro l hl
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hl (show (1:ℝ) < 2 by norm_num)
  have h5 := K_Wmono w X P H (l*t) (2^(j+1)*t) (by gcongr)
  have h6 := hpow (j+1)
  have h7 := (hT t htT).2
  calc _ ≤ 2^(j+1) * levelWidth w X t := h5.trans h6
    _ = 2 * 2^j * levelWidth w X t := by ring
    _ ≤ _ := by gcongr

theorem L_num (l : ℝ) (hl : 32 ≤ l) : Real.exp 2 * (4 * (5*l)^2) * Real.exp (-l) ≤ Real.exp (-(l/2)) := by
  have h1 : (1 + (l-32)/32)^2 ≤ Real.exp ((l-32)/16) := by
    have h := Real.add_one_le_exp ((l-32)/32)
    have : Real.exp ((l-32)/16) = Real.exp ((l-32)/32) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; gcongr
    linarith
  have h2 : (102400:ℝ) ≤ Real.exp 14 := by
    have : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h := Real.exp_one_gt_d9
    calc (102400:ℝ) ≤ 2.7^14 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have h3 : 4 * (5*l)^2 ≤ Real.exp 14 * Real.exp ((l-32)/16) := by
    calc 4 * (5*l)^2 = 102400 * (1 + (l-32)/32)^2 := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ Real.exp 2 * (Real.exp 14 * Real.exp ((l-32)/16)) * Real.exp (-l) := by gcongr
    _ = Real.exp (2 + (14 + (l-32)/16) + -l) := by rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ _ := by apply Real.exp_le_exp.2; linarith

set_option maxHeartbeats 2000000 in
theorem L_out (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hW : SlowlyVaryingWidths w X) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : Polynomial ℝ, p.natDegree ≤ n → ∀ x, (Eb X w (32*n) < x ∨ x < -Eb X (fun x => w (-x)) (32*n)) →
      (1 + |x|) * ((p.eval x)^2 * w x) ≤ η * Cint w (p^2) * (1+x^2)⁻¹ := by
  obtain ⟨f1, f2, f3, f4⟩ := K_facts w X P H
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  obtain ⟨T, hT, hTW⟩ := L_Wgrow w X P H hW
  set C := 2 * levelWidth w X T / T with hC
  have hWT := (hTW T le_rfl).1
  have hC0 : 0 < C := by positivity
  have hlim : Filter.Tendsto (fun u : ℝ => (5*C)^3 * (u^3 * Real.exp (-(1/2) * u))) Filter.atTop (nhds 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3:ℕ):ℝ) (1/2) (by norm_num)).const_mul ((5*C)^3)
    simp only [Real.rpow_natCast, mul_zero] at this
    exact this
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 (hlim.eventually_lt_const hη)
  have g1 := (E_top X w f1 f2 hpos).comp (L_ntop 32 (by norm_num))
  have g2 := (E_top X _ f3 f4 hneg).comp (L_ntop 32 (by norm_num))
  filter_upwards [L_sup w X P H 1 1 one_pos one_pos, tendsto_natCast_atTop_atTop.eventually_ge_atTop (max U T), g1.eventually_ge_atTop X,
    g2.eventually_ge_atTop X, Filter.eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 p hp x hx
  have hUn : U ≤ n := (le_max_left _ _).trans h2
  have hTn : T ≤ n := (le_max_right _ _).trans h2
  simp only [Function.comp] at h3 h4
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h5
  have hn0 : (0:ℝ) < n := by linarith
  by_cases hp0 : p = 0
  · rw [hp0]; simp [Cint]
  have hN : 0 < Cint w (p^2) := C_pos w hw _ (by intro x; rw [Polynomial.eval_pow]; positivity) (pow_ne_zero _ hp0)
  set N := Cint w (p^2) with hN'
  have hwx := f1 x
  set u := -Real.log (w x) with hu
  have hwu : w x = Real.exp (-u) := by rw [hu, neg_neg, Real.exp_log hwx]
  have hWe : ∀ s, levelWidth w X s = Eb X (fun x => w (-x)) s + Eb X w s := fun s => rfl
  obtain ⟨hu32, hxW⟩ : 32 * (n:ℝ) < u ∧ |x| ≤ levelWidth w X u := by
    rcases hx with hx | hx
    · constructor
      · by_contra hc
        push Not at hc
        have := E_le X w f1 f2 hpos (32*n) x (by linarith) (by rw [hwu]; exact Real.exp_le_exp.2 (by linarith))
        linarith
      · rw [abs_of_nonneg (by linarith), hWe]
        have := E_le X w f1 f2 hpos u x (by linarith) hwu.ge
        have := E_nonneg X hX (fun x => w (-x)) u
        linarith
    · constructor
      · by_contra hc
        push Not at hc
        have := E_le X _ f3 f4 hneg (32*n) (-x) (by linarith) (by simp only [neg_neg]; rw [hwu]; exact Real.exp_le_exp.2 (by linarith))
        linarith
      · rw [abs_of_nonpos (by linarith), hWe]
        have := E_le X _ f3 f4 hneg u (-x) (by linarith) (by simp only [neg_neg]; exact hwu.ge)
        have := E_nonneg X hX w u
        linarith
  set l := u / n with hl
  have hul : u = l * n := by rw [hl]; field_simp
  have hl32 : 32 ≤ l := by rw [hl, le_div_iff₀ hn0]; exact hu32.le
  obtain ⟨hWn1, hWn2⟩ := hTW n hTn
  have hWn3 := hWn2 l (by linarith)
  rw [← hul] at hWn3
  set W := levelWidth w X n with hWdef
  have hWe' : W = Eb X (fun x => w (-x)) n + Eb X w n := rfl
  have hxl : |x| ≤ 2 * l * W := hxW.trans hWn3
  have hp1 : (p.eval x)^2 ≤ (Real.exp (1*n + 1*n) * N) * (4*(5*l)^2)^n := by
    refine G_growbig n p hp _ (by positivity) (-Eb X (fun x => w (-x)) n) (Eb X w n) (by linarith) ?_ (5*l) (by linarith) x ?_
    · intro y hy
      have := h1 p hp y (by rw [one_mul]; exact hy.1) (by rw [one_mul]; exact hy.2)
      exact this
    · have e0 := abs_le.1 hxl
      have e1 := E_nonneg X hX (fun x => w (-x)) n
      have e2 := E_nonneg X hX w n
      have e3 : W ≤ l * W := by nlinarith
      rw [abs_le]; constructor <;> nlinarith
  have hpw : (p.eval x)^2 * w x ≤ N * Real.exp (-(1/2)*u) := by
    calc _ ≤ (Real.exp (1*n + 1*n) * N) * (4*(5*l)^2)^n * w x := by gcongr
      _ = N * (Real.exp 2 * (4 * (5*l)^2) * Real.exp (-l))^n := by
        have e5 : ∀ A B C : ℝ, (A * B * C)^n = A^n * B^n * C^n := fun A B C => by rw [mul_pow, mul_pow]
        rw [e5, ← Real.exp_nat_mul, ← Real.exp_nat_mul, hwu, hul]
        rw [show (n:ℝ) * 2 = 1 * n + 1 * n by ring, show (n:ℝ) * -l = -(l*n) by ring]; ring
      _ ≤ N * (Real.exp (-(l/2)))^n := by gcongr; exact L_num l hl32
      _ = _ := by rw [← Real.exp_nat_mul, hul]; congr 2; ring
  have hWC : W ≤ C * n := by
    have := (hTW T le_rfl).2 (n/T) (by rw [le_div_iff₀ hT]; linarith)
    have e : (n:ℝ)/T*T = n := by field_simp
    rw [e] at this
    calc W ≤ _ := this
      _ = C * n := by rw [hC]; ring
  have hx3 : 1 + |x| ≤ 5 * C * u := by
    have : 1 ≤ l * W := by nlinarith
    have h7 : l * W ≤ l * (C * n) := by gcongr
    have h8 : l * (C*n) = C * u := by rw [hul]; ring
    nlinarith
  have hsq : (1 + |x|) * (1 + x^2) ≤ (5*C*u)^3 := by
    have h7 := abs_nonneg x
    calc (1+|x|)*(1+x^2) ≤ (1+|x|)^3 := by
          rw [← sq_abs x]; nlinarith [pow_nonneg h7 2]
      _ ≤ _ := by gcongr
  have hUu := hU u (by linarith)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + |x|) * ((p.eval x)^2 * w x) * (1+x^2) = ((1+|x|)*(1+x^2)) * ((p.eval x)^2 * w x) := by ring
    _ ≤ (5*C*u)^3 * (N * Real.exp (-(1/2)*u)) := by
        apply mul_le_mul hsq hpw (by positivity)
        have : 0 < u := by linarith
        positivity
    _ = N * ((5*C)^3 * (u^3 * Real.exp (-(1/2) * u))) := by ring
    _ ≤ N * η := by gcongr
    _ = _ := by ring

theorem L_loc (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hW : SlowlyVaryingWidths w X) :
    ∀ᶠ n : ℕ in Filter.atTop, Cv (P n) ≤ Eb X w (32*n) + 1 ∧ -Eb X (fun x => w (-x)) (32*n) - 1 ≤ leastZero (P n) := by
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  filter_upwards [L_out w X P H hW (1/4) (by norm_num), Filter.eventually_ge_atTop 1] with n h1 hn
  obtain ⟨hu, hv, -⟩ := C_ends w hw P hP n hn
  have hA0 := E_nonneg X hX w (32*n)
  have hB0 := E_nonneg X hX (fun x => w (-x)) (32*n)
  have hint : MeasureTheory.Integrable (fun x : ℝ => (1+x^2)⁻¹) := integrable_inv_one_add_sq
  -- general
  have gen : ∀ r ∈ (P n).roots, ∀ s : ℝ, (∀ x q : ℝ, 0 ≤ q → (-Eb X (fun x => w (-x)) (32*n) ≤ x ∧ x ≤ Eb X w (32*n) → s * (x - r) * q ≤ - q) ∧
      (s * (x - r) * q ≤ -q + (1+|x|) * q ∨ (-Eb X (fun x => w (-x)) (32*n) ≤ x ∧ x ≤ Eb X w (32*n)) ∨ s * (x-r) * q ≤ -q)) → False := by
    intro r hr s hs
    obtain ⟨q, hq1, hq2, hq3⟩ := C_eig w hw P hP n hn r hr
    set N := Cint w (q^2) with hN
    have hi1 := (C_integrable w hw ((Polynomial.X - Polynomial.C r) * q^2)).const_mul s
    have hi2 := (C_integrable w hw (q^2)).const_mul (-1)
    have hi3 := hint.const_mul (1/4 * N)
    have := MeasureTheory.integral_mono hi1 (hi2.add hi3) (by
      intro x
      have hwx := G_pos w hw x
      have hq0 : 0 ≤ (q.eval x)^2 * w x := by positivity
      have hr0 : 0 ≤ 1/4 * N * (1+x^2)⁻¹ := by positivity
      simp only [Pi.add_apply, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have e : s * ((x - r) * (q.eval x)^2 * w x) = s * (x - r) * ((q.eval x)^2 * w x) := by ring
      rw [e]
      obtain ⟨s1, s2⟩ := hs x _ hq0
      by_cases hin : -Eb X (fun x => w (-x)) (32*n) ≤ x ∧ x ≤ Eb X w (32*n)
      · linarith [s1 hin]
      · have hout := h1 q (by omega) x (by
          by_contra hc
          push Not at hc
          exact hin ⟨hc.2, hc.1⟩)
        rcases s2 with s2 | s2 | s2
        · linarith
        · exact absurd s2 hin
        · linarith)
    simp only [Pi.add_apply] at this
    rw [MeasureTheory.integral_add hi2 hi3, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq] at this
    change s * Cint w _ ≤ -1 * Cint w (q^2) + _ at this
    rw [hq3, ← hN] at this
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  constructor
  · by_contra hc
    push Not at hc
    refine gen _ hv 1 ?_
    intro x q hq
    have h5 := le_abs_self x
    constructor
    · rintro ⟨h3, h4⟩; nlinarith
    · by_cases h6 : x ≤ Eb X w (32*n)
      · right; right; nlinarith
      · left; push Not at h6; nlinarith
  · by_contra hc
    push Not at hc
    refine gen _ hu (-1) ?_
    intro x q hq
    have h5 := neg_abs_le x
    constructor
    · rintro ⟨h3, h4⟩; nlinarith
    · by_cases h6 : -Eb X (fun x => w (-x)) (32*n) ≤ x
      · right; right; nlinarith
      · left; push Not at h6; nlinarith

theorem M_norm (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (n : ℕ) (hn : 1 ≤ n) :
    Cint w ((P n)^2) ≤ 4 * Cint w 1 * ((zeroSpan (P (n+1))/4)^n)^2 := by
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H
  obtain ⟨Q, h1, h2, h3⟩ := A_cheb n (leastZero (P (n+1))) (Cv (P (n+1))) (D_lt w hw P hP (n+1) (by omega))
  have h4 := D_min w hw P hP n Q h1 h2
  have h5 := D_sup w hw P hP (n+1) Q (by omega) _ (fun x hx1 hx2 => h3 x ⟨hx1, hx2⟩)
  have e : zeroSpan (P (n+1)) = Cv (P (n+1)) - leastZero (P (n+1)) := rfl
  rw [e]
  refine h4.trans (h5.trans (le_of_eq ?_))
  ring

theorem M_low (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ n : ℕ in Filter.atTop, levelWidth w X (s*n) ≤ Real.exp (2*s) * zeroSpan (P (n+1)) := by
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  have hWt := (L_Wtop w X P H).comp (L_ntop s hs)
  filter_upwards [L_sup w X P H s s hs hs, L_exp1 (4 * Cint w 1 + 1) (2*s) (by positivity), hWt.eventually_gt_atTop 0,
    Filter.eventually_ge_atTop 1] with n h1 h2 h3 hn
  simp only [Function.comp] at h3
  have hWe : levelWidth w X (s*n) = Eb X (fun x => w (-x)) (s*n) + Eb X w (s*n) := rfl
  have hD := G_Dpos w X P H (n+1) (by omega)
  have hN : 0 < Cint w ((P n)^2) := C_pos w hw _ (by intro x; rw [Polynomial.eval_pow]; positivity) (pow_ne_zero _ (hP n).1.ne_zero)
  by_contra hc
  push Not at hc
  have h4 := A_monic_low n (P n) (hP n).1 (hP n).2.1 (√(Real.exp (s*n+s*n) * Cint w ((P n)^2))) (Real.sqrt_pos.2 (by positivity))
    (-Eb X (fun x => w (-x)) (s*n)) (Eb X w (s*n)) (by linarith) (fun x hx => Real.abs_le_sqrt (h1 (P n) (hP n).2.1.le x hx.1 hx.2))
  have h5 : ((levelWidth w X (s*n)/4)^n)^2 ≤ Real.exp (s*n+s*n) * Cint w ((P n)^2) := by
    rw [← Real.sq_sqrt (show 0 ≤ Real.exp (s*n+s*n) * Cint w ((P n)^2) by positivity)]
    have e : Eb X w (s*n) - -Eb X (fun x => w (-x)) (s*n) = levelWidth w X (s*n) := by rw [hWe]; ring
    rw [e] at h4
    gcongr
  have h6 := M_norm w X P H n hn
  set D := zeroSpan (P (n+1)) with hDdef
  have h7 : ((Real.exp (2*s) * D/4)^n)^2 ≤ ((levelWidth w X (s*n)/4)^n)^2 := by gcongr
  have h8 : ((Real.exp (2*s) * D/4)^n)^2 = Real.exp (2*s*n) * Real.exp (s*n+s*n) * ((D/4)^n)^2 := by
    rw [mul_div_assoc, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [h8] at h7
  have hY : 0 < Real.exp (s*n+s*n) * ((D/4)^n)^2 := by positivity
  have h9 : Real.exp (2*s*n) * (Real.exp (s*n+s*n) * ((D/4)^n)^2) ≤ (4 * Cint w 1) * (Real.exp (s*n+s*n) * ((D/4)^n)^2) := by
    calc _ = Real.exp (2*s*n) * Real.exp (s*n+s*n) * ((D/4)^n)^2 := by ring
      _ ≤ Real.exp (s*n+s*n) * Cint w ((P n)^2) := h7.trans h5
      _ ≤ Real.exp (s*n+s*n) * (4 * Cint w 1 * ((D/4)^n)^2) := by gcongr
      _ = _ := by ring
  have h10 := le_of_mul_le_mul_right h9 hY
  linarith

theorem M_W (w : ℝ → ℝ) (X : ℝ) (hW : SlowlyVaryingWidths w X) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Filter.Tendsto (fun n : ℕ => levelWidth w X (c*n) / levelWidth w X (d*n)) Filter.atTop (nhds 1) := by
  refine ((hW (c/d) (by positivity)).comp (L_ntop d hd)).congr fun n => ?_
  simp only [Function.comp]
  congr 2; field_simp

theorem M_lim (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hW : SlowlyVaryingWidths w X) :
    Filter.Tendsto (fun n : ℕ => zeroSpan (P (n+1)) / levelWidth w X n) Filter.atTop (nhds 1) := by
  have hWt : Filter.Tendsto (fun n : ℕ => levelWidth w X n) Filter.atTop Filter.atTop := (L_Wtop w X P H).comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ a < Real.exp (-(2*s)) := by
      have hc : Continuous (fun s : ℝ => Real.exp (-(2*s))) := by fun_prop
      have h1 := (hc.tendsto 0).eventually_const_lt (show a < Real.exp (-(2*0)) by simpa using ha)
      obtain ⟨e, he1, he2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
      exact ⟨e, he2, he1⟩
    have h1 := (M_W w X hW s 1 hs one_pos).const_mul (Real.exp (-(2*s)))
    rw [mul_one] at h1
    filter_upwards [h1.eventually_const_lt hs2, M_low w X P H s hs, hWt.eventually_gt_atTop 0] with n h2 h3 h4
    refine h2.trans_le ?_
    rw [one_mul, ← mul_div_assoc]
    gcongr
    calc _ ≤ Real.exp (-(2*s)) * (Real.exp (2*s) * zeroSpan (P (n+1))) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp
  · intro a ha
    have h1 := (M_W w X hW 64 1 (by norm_num) one_pos).add (hWt.const_div_atTop 2)
    rw [add_zero] at h1
    have hloc := (Filter.tendsto_add_atTop_nat 1).eventually (L_loc w X P H hW)
    filter_upwards [h1.eventually_lt_const ha, hloc, hWt.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with n h2 h3 h4 h5
    refine lt_of_le_of_lt ?_ h2
    rw [one_mul, ← add_div]
    gcongr
    have hn : (1:ℝ) ≤ n := by exact_mod_cast h5
    have h6 := K_Wmono w X P H (32*((n+1:ℕ):ℝ)) (64*n) (by push_cast; linarith)
    have e1 : levelWidth w X (32*((n+1:ℕ):ℝ)) = Eb X (fun x => w (-x)) (32*((n+1:ℕ):ℝ)) + Eb X w (32*((n+1:ℕ):ℝ)) := rfl
    have e2 : zeroSpan (P (n+1)) = Cv (P (n+1)) - leastZero (P (n+1)) := rfl
    rw [e2]; linarith [h3.1, h3.2]

theorem M_lim2 (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hW : SlowlyVaryingWidths w X) :
    Filter.Tendsto (fun n : ℕ => zeroSpan (P n) / levelWidth w X n) Filter.atTop (nhds 1) := by
  have hWt : Filter.Tendsto (fun n : ℕ => levelWidth w X n) Filter.atTop Filter.atTop := (L_Wtop w X P H).comp tendsto_natCast_atTop_atTop
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h1 : Filter.Tendsto (fun n : ℕ => levelWidth w X ((n+1:ℕ):ℝ) / levelWidth w X n) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (M_W w X hW 2 1 (by norm_num) one_pos) ?_ ?_
    · filter_upwards [hWt.eventually_gt_atTop 0] with n h4
      rw [le_div_iff₀ h4, one_mul]
      exact K_Wmono w X P H _ _ (by push_cast; linarith)
    · filter_upwards [hWt.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1] with n h4 h5
      have hn : (1:ℝ) ≤ n := by exact_mod_cast h5
      rw [one_mul]
      have := K_Wmono w X P H ((n+1:ℕ):ℝ) (2*n) (by push_cast; linarith)
      gcongr
  have h2 := (M_lim w X P H hW).div h1 one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [hWt.eventually_gt_atTop 0] with n h4
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ h4.ne']

theorem M_SV (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hW : SlowlyVaryingWidths w X) :
    SlowlyVaryingSpans P := by
  intro c hc
  have hWt : Filter.Tendsto (fun n : ℕ => levelWidth w X n) Filter.atTop Filter.atTop := (L_Wtop w X P H).comp tendsto_natCast_atTop_atTop
  have hk : Filter.Tendsto (fun n : ℕ => ⌊c * (n:ℝ)⌋₊) Filter.atTop Filter.atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h1 : Filter.Tendsto (fun n : ℕ => levelWidth w X (⌊c * (n:ℝ)⌋₊:ℝ) / levelWidth w X n) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (M_W w X hW (c/2) 1 (by positivity) one_pos) (M_W w X hW c 1 hc one_pos) ?_ ?_
    · filter_upwards [hWt.eventually_gt_atTop 0, (L_ntop c hc).eventually_ge_atTop 2] with n h4 h5
      rw [one_mul]
      have := Nat.lt_floor_add_one (c*(n:ℝ))
      have := K_Wmono w X P H (c/2*n) (⌊c * (n:ℝ)⌋₊:ℝ) (by linarith)
      gcongr
    · filter_upwards [hWt.eventually_gt_atTop 0] with n h4
      rw [one_mul]
      have := K_Wmono w X P H (⌊c * (n:ℝ)⌋₊:ℝ) (c*n) (Nat.floor_le (by positivity))
      gcongr
  have h2 := M_lim2 w X P H hW
  have h3 := ((h2.comp hk).mul h1).div h2 one_ne_zero
  rw [mul_one, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [hWt.eventually_gt_atTop 0, (hWt.comp hk).eventually_gt_atTop 0, Filter.eventually_ge_atTop 2] with n h4 h5 h6
  have := G_Dpos w X P H n h6
  simp only [Function.comp, Pi.div_apply, Pi.mul_apply] at h5 ⊢
  field_simp

theorem M_unif (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hW : SlowlyVaryingWidths w X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x, leastZero (P n) ≤ x → x ≤ Cv (P n) →
      ((P n).eval x)^2 ≤ Real.exp (ε*n) * ((zeroSpan (P n)/4)^n)^2 := by
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  obtain ⟨f1, f2, f3, f4⟩ := K_facts w X P H
  set s := min (ε/6) 1 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ ε/6 := min_le_left _ _
  have hs2 : s ≤ 1 := min_le_right _ _
  obtain ⟨e, he, he2⟩ := L_e (Real.exp s) (Real.one_lt_exp_iff.2 hs0)
  have hWt : Filter.Tendsto (fun n : ℕ => levelWidth w X (s*n)) Filter.atTop Filter.atTop := (L_Wtop w X P H).comp (L_ntop s hs0)
  have hr := ((M_W w X hW 32 s (by norm_num) hs0).sub_const 1).add (hWt.const_div_atTop 1)
  rw [sub_self, add_zero] at hr
  filter_upwards [L_sup w X P H s s hs0 hs0, L_exp1 (4 * Cint w 1) s hs0, L_loc w X P H hW, hWt.eventually_gt_atTop 0,
    hr.eventually_lt_const (show 0 < e/2 by positivity), Filter.eventually_ge_atTop 2,
    (G_succ w X P H (M_SV w X P H hW)).eventually_lt_const (Real.one_lt_exp_iff.2 hs0)] with n h1 h2 h3 h4 h5 h6 h7 x hx1 hx2
  have hD := G_Dpos w X P H n h6
  have hD1 := G_Dpos w X P H (n+1) (by omega)
  have hN : 0 < Cint w ((P n)^2) := C_pos w hw _ (by intro x; rw [Polynomial.eval_pow]; positivity) (pow_ne_zero _ (hP n).1.ne_zero)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have m1 := E_mono X hX w f1 f2 hpos (s*n) (32*n) (by nlinarith)
  have m2 := E_mono X hX _ f3 f4 hneg (s*n) (32*n) (by nlinarith)
  have hWe : ∀ s, levelWidth w X s = Eb X (fun x => w (-x)) s + Eb X w s := fun s => rfl
  have h8 : levelWidth w X (32*n) - levelWidth w X (s*n) + 1 ≤ e/2 * levelWidth w X (s*n) := by
    have : levelWidth w X (32*n) / levelWidth w X (s*n) - 1 + 1/levelWidth w X (s*n) = (levelWidth w X (32*n) - levelWidth w X (s*n) + 1) / levelWidth w X (s*n) := by
      rw [add_div, sub_div, div_self h4.ne']
    rw [this, div_lt_iff₀ h4] at h5
    exact h5.le
  have h9 := hWe (s*n)
  have h10 := hWe (32*n)
  have g := G_growsq n (P n) (hP n).2.1.le (Real.exp (s*n+s*n) * Cint w ((P n)^2)) (by positivity)
    (-Eb X (fun x => w (-x)) (s*n)) (Eb X w (s*n)) (by linarith) (fun y hy => h1 (P n) (hP n).2.1.le y hy.1 hy.2) e he.le x (by
      have e3 : (1+e) * (Eb X w (s*n) - -Eb X (fun x => w (-x)) (s*n)) = levelWidth w X (s*n) + 2 * (e/2 * levelWidth w X (s*n)) := by
        rw [h9]; ring
      rw [e3, abs_le]; constructor <;> linarith [h3.1, h3.2])
  refine g.trans ?_
  have p1 : ((1 + e + √((1+e)^2-1))^n)^2 ≤ Real.exp (s*n) := by
    rw [← pow_mul, mul_comm n 2, pow_mul, mul_comm s, Real.exp_nat_mul]
    gcongr
  have p2 := M_norm w X P H n (by omega)
  have p3 : ((zeroSpan (P (n+1))/4)^n)^2 ≤ Real.exp (s*n+s*n) * ((zeroSpan (P n)/4)^n)^2 := by
    rw [div_lt_iff₀ hD] at h7
    calc _ ≤ ((Real.exp s * zeroSpan (P n)/4)^n)^2 := by gcongr
      _ = _ := by
        rw [mul_div_assoc, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
  calc _ ≤ (Real.exp (s*n+s*n) * (Real.exp (s*n) * (Real.exp (s*n+s*n) * ((zeroSpan (P n)/4)^n)^2))) * Real.exp (s*n) := by
        have : Cint w ((P n)^2) ≤ Real.exp (s*n) * (Real.exp (s*n+s*n) * ((zeroSpan (P n)/4)^n)^2) := by
          refine p2.trans ?_
          gcongr
        gcongr
    _ = Real.exp ((s*n+s*n) + (s*n) + (s*n+s*n) + s*n) * ((zeroSpan (P n)/4)^n)^2 := by
        rw [Real.exp_add ((s*n+s*n) + (s*n) + (s*n+s*n)), Real.exp_add ((s*n+s*n) + (s*n)) (s*n+s*n), Real.exp_add (s*n+s*n) (s*n)]; ring
    _ ≤ _ := by
        gcongr
        nlinarith

theorem N_ne (a z : ℂ) (ha : ‖a‖ = 1) (hz : ‖z‖ < 1) : 0 < (1 - a * z).re ∧ 1 - a * z ≠ 0 := by
  have h1 : ‖a * z‖ < 1 := by rw [norm_mul, ha, one_mul]; exact hz
  have h2 := (abs_le.1 (Complex.abs_re_le_norm (a*z))).2
  have h3 : 0 < (1 - a * z).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  exact ⟨h3, fun h => by rw [h] at h3; simp at h3⟩

theorem N_logdiff (a z : ℂ) (ha : ‖a‖ = 1) (hz : ‖z‖ < 1) :
    HasDerivAt (fun z => Complex.log (1 - a * z)) (-a * ((1 - a * z)^1)⁻¹) z := by
  have h1 : HasDerivAt (fun z => 1 - a * z) (-a) z := by
    simpa using ((hasDerivAt_id z).const_mul a).const_sub 1
  have h2 := h1.clog (Or.inl (N_ne a z ha hz).1)
  rw [pow_one, ← div_eq_mul_inv]; exact h2

theorem N_iter (a : ℂ) (ha : ‖a‖ = 1) (k : ℕ) : ∀ z : ℂ, ‖z‖ < 1 →
    iteratedDeriv (k+1) (fun z => Complex.log (1 - a * z)) z = -(k.factorial : ℂ) * a^(k+1) * ((1 - a*z)^(k+1))⁻¹ := by
  induction k with
  | zero =>
    intro z hz
    rw [zero_add, iteratedDeriv_one, (N_logdiff a z ha hz).deriv]; simp
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (k+1) (fun z => Complex.log (1 - a * z)) =ᶠ[nhds z]
        fun z => -(k.factorial : ℂ) * a^(k+1) * ((1 - a*z)^(k+1))⁻¹ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      exact ih y hy
    rw [hev.deriv_eq]
    have hne := (N_ne a z ha hz).2
    have h1 : HasDerivAt (fun z => 1 - a * z) (-a) z := by
      simpa using ((hasDerivAt_id z).const_mul a).const_sub 1
    have h2 := ((h1.fun_pow (k+1)).fun_inv (pow_ne_zero _ hne)).const_mul (-(k.factorial : ℂ) * a^(k+1))
    rw [h2.deriv, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem N_key (s : Finset ℝ) (θ : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∏ x ∈ s, ((1 - Complex.exp (θ x * Complex.I) * z) * (1 - Complex.exp (-(θ x) * Complex.I) * z))‖ ≤ Real.exp A)
    (k : ℕ) : |∑ x ∈ s, Real.cos ((k+1:ℕ) * θ x)| ≤ (k+1) * 2^(k+1) * A := by
  set F : ℂ → ℂ := fun z => ∏ x ∈ s, ((1 - Complex.exp (θ x * Complex.I) * z) * (1 - Complex.exp (-(θ x) * Complex.I) * z)) with hF
  set g : ℂ → ℂ := fun z => ∑ x ∈ s, (Complex.log (1 - Complex.exp (θ x * Complex.I) * z) + Complex.log (1 - Complex.exp (-(θ x) * Complex.I) * z)) with hg
  have na : ∀ x, ‖Complex.exp (θ x * Complex.I)‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have nb : ∀ x, ‖Complex.exp (-(θ x) * Complex.I)‖ = 1 := fun x => by
    have := Complex.norm_exp_ofReal_mul_I (-(θ x)); push_cast at this; exact this
  have hFd : Differentiable ℂ F := by rw [hF]; fun_prop
  have hFle : ∀ z : ℂ, ‖z‖ < 1 → ‖F z‖ ≤ Real.exp A := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 1) Metric.isBounded_ball hFd.diffContOnCl ?_ (subset_closure (by simpa using hz))
    intro y hy
    rw [frontier_ball _ one_ne_zero] at hy
    exact h y (by simpa using hy)
  have hexp : ∀ z : ℂ, ‖z‖ < 1 → Complex.exp (g z) = F z := by
    intro z hz
    rw [hg, hF]
    simp only [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro x _
    rw [Complex.exp_add, Complex.exp_log (N_ne _ z (na x) hz).2, Complex.exp_log (N_ne _ z (nb x) hz).2]
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    apply DifferentiableAt.differentiableWithinAt
    rw [hg]
    apply DifferentiableAt.fun_sum
    intro x _
    exact (N_logdiff _ z (na x) hz').differentiableAt.add (N_logdiff _ z (nb x) hz').differentiableAt
  have hg0 : g 0 = 0 := by simp [hg]
  have hmap : Set.MapsTo g (Metric.ball 0 1) {z | z.re ≤ A} := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    have := hFle z hz'
    rw [← hexp z hz', Complex.norm_exp] at this
    exact Real.exp_le_exp.1 this
  have hbd : ∀ z ∈ Metric.sphere (0:ℂ) (1/2), ‖g z‖ ≤ 2 * A := by
    intro z hz
    have hz' : ‖z‖ = 1/2 := by simpa using hz
    have := Complex.borelCaratheodory_zero hA hgd hmap one_pos (by rw [Metric.mem_ball, dist_zero_right, hz']; norm_num) hg0
    rw [hz'] at this
    refine this.trans (le_of_eq ?_); norm_num
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (k+1) (show (0:ℝ) < 1/2 by norm_num)
    (f := g) (c := 0) ((hgd.mono (by
      rw [closure_ball _ (by norm_num)]
      exact Metric.closedBall_subset_ball (by norm_num))).diffContOnCl) hbd
  have hcd : ∀ a : ℂ, ‖a‖ = 1 → ContDiffAt ℂ ((k+1:ℕ)) (fun z => Complex.log (1 - a * z)) 0 := by
    intro a ha
    have : AnalyticAt ℂ (fun z => Complex.log (1 - a * z)) 0 := by
      apply DifferentiableOn.analyticAt (s := Metric.ball 0 1) _ (Metric.ball_mem_nhds _ one_pos)
      intro z hz
      exact (N_logdiff a z ha (by simpa using hz)).differentiableAt.differentiableWithinAt
    exact this.contDiffAt
  have hval : iteratedDeriv (k+1) g 0 = ((-(2 * (k.factorial:ℝ)) * ∑ x ∈ s, Real.cos ((k+1:ℕ) * θ x) : ℝ) : ℂ) := by
    rw [hg, iteratedDeriv_fun_sum (fun x _ => (hcd _ (na x)).add (hcd _ (nb x)))]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [iteratedDeriv_fun_add (hcd _ (na x)) (hcd _ (nb x)), N_iter _ (na x) k 0 (by simp), N_iter _ (nb x) k 0 (by simp)]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.cos]
    simp only [mul_zero, sub_zero, one_pow, inv_one, mul_one]
    push_cast
    rw [show ((k:ℂ)+1) * (↑(θ x) * Complex.I) = (↑k + 1) * ↑(θ x) * Complex.I by ring,
      show ((k:ℂ)+1) * (-↑(θ x) * Complex.I) = -((↑k + 1) * ↑(θ x)) * Complex.I by ring]
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity), Nat.factorial_succ] at hC
  have hkf : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have e : (((k+1) * k.factorial : ℕ):ℝ) * (2*A) / (1/2)^(k+1) = 2 * (k.factorial:ℝ) * ((k+1) * 2^(k+1) * A) := by
    push_cast
    rw [one_div, inv_pow, div_inv_eq_mul]; ring
  rw [e] at hC
  exact le_of_mul_le_mul_left hC (by positivity)

theorem N_poly (Z : ℕ → Finset ℝ) (t : ℕ → ℝ → ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → Filter.Tendsto (fun n : ℕ => (∑ x ∈ Z n, Real.cos (k * t n x)) / n) Filter.atTop (nhds 0))
    (hcard : ∀ᶠ n in Filter.atTop, (Z n).card = n) (p : Polynomial ℝ) :
    Filter.Tendsto (fun n : ℕ => (∑ x ∈ Z n, p.eval (Real.cos (t n x))) / n) Filter.atTop
      (nhds ((∫ θ in (0:ℝ)..Real.pi, p.eval (Real.cos θ)) / Real.pi)) := by
  set S : Submodule ℝ (Polynomial ℝ) := Submodule.span ℝ (Set.range fun k : ℤ => Polynomial.Chebyshev.T ℝ k) with hS
  have hmem : ∀ q : Polynomial ℝ, q ∈ S := by
    have hX : ∀ q ∈ S, Polynomial.X * q ∈ S := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        have e : (Polynomial.X * Polynomial.Chebyshev.T ℝ k : Polynomial ℝ) =
            (1/2:ℝ) • (Polynomial.Chebyshev.T ℝ (k+1) + Polynomial.Chebyshev.T ℝ (k-1)) := by
          have h1 := Polynomial.Chebyshev.T_add_one ℝ k
          rw [h1, sub_add_cancel, mul_assoc, ← Polynomial.C_mul', ← mul_assoc]
          have : (Polynomial.C (1/2:ℝ) * 2 : Polynomial ℝ) = 1 := by
            have : (2 : Polynomial ℝ) = Polynomial.C 2 := rfl
            rw [this, ← Polynomial.C_mul]; norm_num
          rw [this, one_mul]
        simp only
        rw [e]
        exact S.smul_mem _ (S.add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
      | zero => rw [mul_zero]; exact S.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
      | smul a x _ hx => rw [mul_smul_comm]; exact S.smul_mem _ hx
    have h1 : (1 : Polynomial ℝ) ∈ S := Submodule.subset_span ⟨0, by simp⟩
    have hpow : ∀ k : ℕ, (Polynomial.X^k : Polynomial ℝ) ∈ S := by
      intro k
      induction k with
      | zero => simpa using h1
      | succ k ih => rw [pow_succ']; exact hX _ ih
    intro q
    rw [q.as_sum_range_C_mul_X_pow]
    apply S.sum_mem
    intro i _
    rw [Polynomial.C_mul']; exact S.smul_mem _ (hpow i)
  have hic : ∀ q : Polynomial ℝ, IntervalIntegrable (fun θ => q.eval (Real.cos θ)) MeasureTheory.volume 0 Real.pi :=
    fun q => (q.continuous.comp Real.continuous_cos).intervalIntegrable _ _
  have := hmem p
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    simp only
    have hI : (∫ θ in (0:ℝ)..Real.pi, (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ)) =
        ∫ (x : ℝ), Polynomial.eval x (Polynomial.Chebyshev.T ℝ k) ∂Polynomial.Chebyshev.measureT :=
      (Polynomial.Chebyshev.integral_measureT_eq_integral_cos (f := fun x => Polynomial.eval x (Polynomial.Chebyshev.T ℝ k))).symm
    by_cases hk : k = 0
    · subst hk
      simp only [Polynomial.Chebyshev.T_zero, Polynomial.eval_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        div_self Real.pi_ne_zero, Finset.sum_const, nsmul_eq_mul]
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [hcard, Filter.eventually_ge_atTop 1] with n hn hn1
      have : (n:ℝ) ≠ 0 := by positivity
      rw [hn, div_self this]
    · rw [hI, Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero hk, zero_div]
      refine (h k.natAbs (by omega)).congr fun n => ?_
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Polynomial.Chebyshev.T_real_cos]
      have : ((k.natAbs : ℕ) : ℝ) = |(k:ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
      rw [this]
      rcases abs_choice (k:ℝ) with h | h <;> rw [h]
      rw [neg_mul, Real.cos_neg]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Polynomial.eval_add]
    rw [intervalIntegral.integral_add (hic x) (hic y), add_div]
    refine (hx.add hy).congr fun n => ?_
    rw [Finset.sum_add_distrib, add_div]
  | smul a x _ hx =>
    simp only [Polynomial.eval_smul, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
    refine (hx.const_mul a).congr fun n => ?_
    rw [← Finset.mul_sum, mul_div_assoc]

theorem N_cont (Z : ℕ → Finset ℝ) (t : ℕ → ℝ → ℝ) (ht : ∀ n x, 0 ≤ t n x ∧ t n x ≤ Real.pi)
    (h : ∀ k : ℕ, 1 ≤ k → Filter.Tendsto (fun n : ℕ => (∑ x ∈ Z n, Real.cos (k * t n x)) / n) Filter.atTop (nhds 0))
    (hcard : ∀ᶠ n in Filter.atTop, (Z n).card = n) (g : ℝ → ℝ) (hg : Continuous g) :
    Filter.Tendsto (fun n : ℕ => (∑ x ∈ Z n, g (t n x)) / n) Filter.atTop
      (nhds ((∫ θ in (0:ℝ)..Real.pi, g θ) / Real.pi)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun y => g (Real.arccos y))
    (hg.comp Real.continuous_arccos).continuousOn (ε/4) (by positivity)
  have hp' : ∀ θ, 0 ≤ θ → θ ≤ Real.pi → |p.eval (Real.cos θ) - g θ| ≤ ε/4 := by
    intro θ h1 h2
    have := hp (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    rw [Real.arccos_cos h1 h2] at this
    exact this.le
  have hlim := N_poly Z t h hcard p
  rw [Metric.tendsto_atTop'] at hlim
  obtain ⟨N, hN⟩ := hlim (ε/4) (by positivity)
  obtain ⟨N', hN'⟩ := Filter.eventually_atTop.1 hcard
  refine ⟨N + N', fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hN' n (by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : |(∑ x ∈ Z n, p.eval (Real.cos (t n x))) / n - (∑ x ∈ Z n, g (t n x)) / n| ≤ ε/4 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ x ∈ Z n, ε/4 := Finset.sum_le_sum fun x _ => hp' _ (ht n x).1 (ht n x).2
      _ = _ := by rw [Finset.sum_const, h2, nsmul_eq_mul]; ring
  have h4 : |(∫ θ in (0:ℝ)..Real.pi, p.eval (Real.cos θ)) / Real.pi - (∫ θ in (0:ℝ)..Real.pi, g θ) / Real.pi| ≤ ε/4 := by
    have hpi1 : IntervalIntegrable (fun θ => p.eval (Real.cos θ)) MeasureTheory.volume 0 Real.pi :=
      (p.continuous.comp Real.continuous_cos).intervalIntegrable _ _
    rw [← sub_div, ← intervalIntegral.integral_sub hpi1 (hg.intervalIntegrable _ _),
      abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (C := ε/4) (f := fun θ => p.eval (Real.cos θ) - g θ) (by
      intro θ hθ
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      exact hp' θ hθ.1.le hθ.2)
    rw [sub_zero, abs_of_pos Real.pi_pos] at this
    exact this
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h3 h4
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

theorem N_arc (Z : ℕ → Finset ℝ) (t : ℕ → ℝ → ℝ) (ht : ∀ n x, 0 ≤ t n x ∧ t n x ≤ Real.pi)
    (h : ∀ k : ℕ, 1 ≤ k → Filter.Tendsto (fun n : ℕ => (∑ x ∈ Z n, Real.cos (k * t n x)) / n) Filter.atTop (nhds 0))
    (hcard : ∀ᶠ n in Filter.atTop, (Z n).card = n) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    Filter.Tendsto (fun n : ℕ => (∑ x ∈ Z n, (if t n x ∈ Set.Ioo a b then (1:ℝ) else 0)) / n) Filter.atTop
      (nhds ((b - a) / Real.pi)) := by
  have hpi := Real.pi_pos
  rw [tendsto_order]
  constructor
  · intro c hc
    -- choose δ
    obtain ⟨δ, hδ, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ < b - a ∧ c < (b - a - 2*δ)/Real.pi := by
      rw [lt_div_iff₀ hpi] at hc
      refine ⟨min ((b - a)/4) ((b - a - c*Real.pi)/4), lt_min (by linarith) (by linarith), ?_, ?_⟩
      · linarith [min_le_left ((b - a)/4) ((b - a - c*Real.pi)/4)]
      · rw [lt_div_iff₀ hpi]
        linarith [min_le_right ((b - a)/4) ((b - a - c*Real.pi)/4)]
    set g : ℝ → ℝ := fun θ => max 0 (min 1 (min ((θ-a)/δ) ((b-θ)/δ))) with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    have hint : b - a - 2*δ ≤ ∫ θ in (0:ℝ)..Real.pi, g θ := by
      calc b - a - 2*δ = ∫ θ in (a+δ)..(b-δ), (1:ℝ) := by simp; ring
        _ ≤ ∫ θ in (a+δ)..(b-δ), g θ := by
          apply intervalIntegral.integral_mono_on (by linarith) (by simp) (hgc.intervalIntegrable _ _)
          intro θ hθ
          refine le_max_of_le_right (le_min le_rfl (le_min ?_ ?_))
          · rw [le_div_iff₀ hδ]; linarith [hθ.1]
          · rw [le_div_iff₀ hδ]; linarith [hθ.2]
        _ ≤ _ := by
          apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) _ (hgc.intervalIntegrable _ _)
          exact Filter.Eventually.of_forall fun θ => le_max_left _ _
    have hl := N_cont Z t ht h hcard g hgc
    have hc2 : c < (∫ θ in (0:ℝ)..Real.pi, g θ) / Real.pi := hδ3.trans_le (by gcongr)
    filter_upwards [hl.eventually_const_lt hc2] with n hn
    refine hn.trans_le ?_
    gcongr with x hx
    split_ifs with hin
    · exact max_le zero_le_one (min_le_left _ _)
    · apply max_le le_rfl
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hin
      rcases hin with hin | hin
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
  · intro c hc
    obtain ⟨δ, hδ, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ (b - a + 2*δ)/Real.pi < c := by
      rw [gt_iff_lt, div_lt_iff₀ hpi] at hc
      refine ⟨(c*Real.pi - (b-a))/4, by linarith, ?_⟩
      rw [div_lt_iff₀ hpi]; linarith
    set g : ℝ → ℝ := fun θ => max 0 (min 1 (min (1+(θ-a)/δ) (1+(b-θ)/δ))) with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    have hint : ∫ θ in (0:ℝ)..Real.pi, g θ ≤ b - a + 2*δ := by
      calc _ ≤ ∫ θ in (min 0 (a-δ))..(max Real.pi (b+δ)), g θ := by
            apply intervalIntegral.integral_mono_interval (min_le_left _ _) hpi.le (le_max_left _ _) _ (hgc.intervalIntegrable _ _)
            exact Filter.Eventually.of_forall fun θ => le_max_left _ _
        _ = (∫ θ in (min 0 (a-δ))..(a-δ), g θ) + (∫ θ in (a-δ)..(b+δ), g θ) + ∫ θ in (b+δ)..(max Real.pi (b+δ)), g θ := by
            rw [intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _),
              intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
        _ ≤ 0 + (b - a + 2*δ) + 0 := by
            have hz : ∀ θ, θ ≤ a - δ ∨ b + δ ≤ θ → g θ = 0 := by
              intro θ hθ
              apply max_eq_left
              rcases hθ with hθ | hθ
              · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
                have : (θ-a)/δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
                linarith
              · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
                have : (b-θ)/δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
                linarith
            have i1 : (∫ θ in (min 0 (a-δ))..(a-δ), g θ) = 0 := by
              rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
              · simp
              · intro θ hθ
                rw [Set.uIcc_of_le (min_le_right _ _)] at hθ
                exact hz θ (Or.inl hθ.2)
            have i3 : (∫ θ in (b+δ)..(max Real.pi (b+δ)), g θ) = 0 := by
              rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
              · simp
              · intro θ hθ
                rw [Set.uIcc_of_le (le_max_right _ _)] at hθ
                exact hz θ (Or.inr hθ.1)
            have i2 : (∫ θ in (a-δ)..(b+δ), g θ) ≤ b - a + 2*δ := by
              calc _ ≤ ∫ θ in (a-δ)..(b+δ), (1:ℝ) := by
                    apply intervalIntegral.integral_mono_on (by linarith) (hgc.intervalIntegrable _ _) (by simp)
                    intro θ _
                    exact max_le zero_le_one (min_le_left _ _)
                _ = _ := by simp; ring
            rw [i1, i3]; linarith
        _ = _ := by ring
    have hl := N_cont Z t ht h hcard g hgc
    have hc2 : (∫ θ in (0:ℝ)..Real.pi, g θ) / Real.pi < c := lt_of_le_of_lt (by gcongr) hδ3
    filter_upwards [hl.eventually_lt_const hc2] with n hn
    refine lt_of_le_of_lt ?_ hn
    gcongr with x hx
    split_ifs with hin
    · refine le_max_of_le_right (le_min le_rfl (le_min ?_ ?_))
      · have : 0 ≤ (t n x - a)/δ := div_nonneg (by linarith [hin.1]) hδ.le
        linarith
      · have : 0 ≤ (b - t n x)/δ := div_nonneg (by linarith [hin.2]) hδ.le
        linarith
    · exact le_max_left _ _

theorem R_circ (θ φ : ℝ) (z : ℂ) (hz : Complex.exp (φ * Complex.I) = z) :
    ‖(1 - Complex.exp (θ * Complex.I) * z) * (1 - Complex.exp (-(θ) * Complex.I) * z)‖ = 2 * |Real.cos φ - Real.cos θ| := by
  have e1 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have e2 : Complex.exp (φ * Complex.I) * Complex.exp (-(φ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have e3 : (1 - Complex.exp (θ * Complex.I) * z) * (1 - Complex.exp (-(θ) * Complex.I) * z) =
      z * ((2 * (Real.cos φ - Real.cos θ) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.cos, Complex.cos, ← hz]
    linear_combination (Complex.exp (φ * Complex.I))^2 * e1 - e2
  have hz1 : ‖z‖ = 1 := by rw [← hz]; exact Complex.norm_exp_ofReal_mul_I _
  rw [e3, norm_mul, hz1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem R_ang (w : ℝ → ℝ) (X : ℝ) (P : ℕ → Polynomial ℝ) (H : Std w X P) (hW : SlowlyVaryingWidths w X) :
    AngularLaw P := by
  classical
  have H' := H
  obtain ⟨hw, hX, hpos, hneg, hP⟩ := H'
  set Z : ℕ → Finset ℝ := fun n => ⟨(P n).roots, (C_roots w hw P hP n).1⟩ with hZ
  have hZc : ∀ n, (Z n).card = n := fun n => (C_roots w hw P hP n).2
  set t : ℕ → ℝ → ℝ := fun n x => contractedAngle (P n) x with ht
  have ht' : ∀ n x, 0 ≤ t n x ∧ t n x ≤ Real.pi := fun n x => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hprod : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖z‖ = 1 →
      ‖∏ x ∈ Z n, ((1 - Complex.exp (t n x * Complex.I) * z) * (1 - Complex.exp (-(t n x) * Complex.I) * z))‖ ≤ Real.exp (ε * n) := by
    intro ε hε
    filter_upwards [M_unif w X P H hW (2*ε) (by positivity), Filter.eventually_ge_atTop 2] with n h1 hn z hz
    obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff z).1 hz
    have hD := G_Dpos w X P H n hn
    have hDe : zeroSpan (P n) = Cv (P n) - leastZero (P n) := rfl
    set D := zeroSpan (P n) with hDd
    set y := leastZero (P n) + D * (1 + Real.cos φ)/2 with hy
    have hc1 := Real.neg_one_le_cos φ
    have hc2 := Real.cos_le_one φ
    have h2 := h1 y (by rw [hy]; have : 0 ≤ D * (1 + Real.cos φ) := mul_nonneg hD.le (by linarith)
                        linarith) (by rw [hy]; have : D * (1 + Real.cos φ) ≤ D * 2 := by gcongr; linarith
                                      linarith)
    have hfac : ∀ x ∈ Z n, ‖(1 - Complex.exp (t n x * Complex.I) * z) * (1 - Complex.exp (-(t n x) * Complex.I) * z)‖ = (4/D) * |y - x| := by
      intro x hx
      rw [R_circ _ φ z hφ]
      have h3 := (C_ends w hw P hP n (by omega)).2.2 x hx
      have h4 : Real.cos (t n x) = 2 * (x - leastZero (P n)) / D - 1 := by
        have h5 : 0 ≤ 2 * (x - leastZero (P n)) / D := div_nonneg (by linarith [h3.1]) hD.le
        have h6 : 2 * (x - leastZero (P n)) / D ≤ 2 := by rw [div_le_iff₀ hD]; linarith [h3.2]
        exact Real.cos_arccos (by linarith) (by linarith)
      have h7 : Real.cos φ - Real.cos (t n x) = 2/D * (y - x) := by
        rw [h4, hy]; field_simp; ring
      rw [h7, abs_mul, abs_of_pos (by positivity : 0 < 2/D)]; ring
    rw [norm_prod, Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hZc, ← Finset.abs_prod]
    have hPy : ∏ x ∈ Z n, (y - x) = (P n).eval y := by
      have h8 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP n).1 (by rw [(C_roots w hw P hP n).2, (hP n).2.1])
      conv_rhs => rw [← h8]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      simp only [Finset.prod, hZ, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hPy]
    have h9 : |(P n).eval y| ≤ Real.exp (ε*n) * (D/4)^n := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      refine h2.trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    calc _ ≤ (4/D)^n * (Real.exp (ε*n) * (D/4)^n) := by gcongr
      _ = Real.exp (ε*n) * ((4/D)*(D/4))^n := by rw [mul_pow]; ring
      _ = _ := by rw [show 4/D*(D/4) = 1 by field_simp, one_pow, mul_one]
  have hcos : ∀ k : ℕ, 1 ≤ k → Filter.Tendsto (fun n : ℕ => (∑ x ∈ Z n, Real.cos (k * t n x)) / n) Filter.atTop (nhds 0) := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    set B : ℝ := (k+1) * 2^(k+1) with hB
    have hB0 : 0 < B := by positivity
    filter_upwards [hprod (ε/(2*B)) (by positivity), Filter.eventually_ge_atTop 1] with n h1 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have := N_key (Z n) (t n) (ε/(2*B)*n) (by positivity) h1 k
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    refine lt_of_le_of_lt this ?_
    rw [← hB]
    have : B * (ε/(2*B)*n) = ε/2 * n := by field_simp
    rw [this]
    nlinarith [mul_pos hε hn0]
  intro a b ha hab hb
  refine (N_arc Z t ht' hcos (Filter.Eventually.of_forall hZc) a b ha hab hb).congr fun n => ?_
  unfold arcFrequency
  rw [(hP n).2.1, Finset.sum_boole]
  simp only
  congr 2

end Prove2MeErdosContractedZeros.Proof_monotone_tails_criterion

open Prove2MeErdosContractedZeros.Proof_monotone_tails_criterion

theorem Prove2MeErdosContractedZeros.monotone_tails_criterion
    (w : ℝ → ℝ) (hw : IsWeight w) (X : ℝ) (hX : 0 < X)
    (hpos : AntitoneOn w (Set.Ici X))
    (hneg : AntitoneOn (fun x : ℝ => w (-x)) (Set.Ici X))
    (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) :
    (AngularLaw P ↔ SlowlyVaryingSpans P) ∧
    (SlowlyVaryingSpans P ↔ SlowlyVaryingWidths w X) := by
  have H : Std w X P := ⟨hw, hX, hpos, hneg, hP⟩
  have h1 : AngularLaw P → SlowlyVaryingSpans P := fun h => F_ext w hw P hP (F_main w hw P hP h)
  have h2 : SlowlyVaryingSpans P → SlowlyVaryingWidths w X := K_main w X P H
  have h3 : SlowlyVaryingWidths w X → AngularLaw P := R_ang w X P H
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨h2, fun h => h1 (h3 h)⟩⟩
