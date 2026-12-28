-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosPrefixPowers.Proof_sharp_limsup_extrema.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosPrefixPowers

open Filter Prove2MeErdosPrefixPowers
open scoped ENNReal Topology

namespace Prove2MeErdosPrefixPowers.Proof_sharp_limsup_extrema

noncomputable def chV (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n+2) => 2 * a * chV a (n+1) - chV a n

noncomputable def chT (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | (n+2) => 2 * a * chT a (n+1) - chT a n

noncomputable def chW (q : ℕ) (a : ℝ) : ℝ :=
  q + 2 * ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * chT a j

noncomputable def chC (q d : ℕ) (a : ℝ) : ℝ :=
  (2 * ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * chV a (j-d)) / chW q a

noncomputable def DD (q : ℕ) : ℝ :=
  (∑ r ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * (r : ℝ) / (q : ℝ))) / 4

lemma fejer (ξ : ℂ) (h : ‖ξ‖ = 1) (q : ℕ) :
    (q:ℝ) + 2 * ∑ k ∈ Finset.Ico 1 q, ((q:ℝ) - k) * (ξ^k).re = ‖∑ j ∈ Finset.range q, ξ^j‖^2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : ((starRingEnd ℂ) (∑ j ∈ Finset.range q, ξ^j) * ξ^q) = ∑ k ∈ Finset.Ico 1 (q+1), ξ^k := by
      rw [map_sum, Finset.sum_mul, Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
      refine Finset.sum_congr (by simp) fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have e : (starRingEnd ℂ) ξ * ξ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num
      rw [map_pow]
      have : q = (q-1-j) + (1+j) := by omega
      conv_lhs => rw [this, pow_add]
      rw [show q - 1 - j + (1+j) - 1 - j = q - 1 - j by omega, ← mul_assoc, ← mul_pow, e, one_pow, one_mul]
    have h2 : ‖∑ j ∈ Finset.range (q+1), ξ^j‖^2 = ‖∑ j ∈ Finset.range q, ξ^j‖^2 + 1 + 2 * (∑ k ∈ Finset.Ico 1 (q+1), ξ^k).re := by
      rw [← h1, Finset.sum_range_succ, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_pow, h]
      have : ((∑ j ∈ Finset.range q, ξ^j) * (starRingEnd ℂ) (ξ^q)).re = ((starRingEnd ℂ) (∑ j ∈ Finset.range q, ξ^j) * ξ^q).re := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [this]; ring
    rw [h2, ← ih, Complex.re_sum]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    rw [Finset.sum_Ico_succ_top hq, Finset.sum_Ico_succ_top hq]
    have : ∑ k ∈ Finset.Ico 1 q, (((q+1:ℕ):ℝ) - k) * (ξ^k).re = ∑ k ∈ Finset.Ico 1 q, ((q:ℝ) - k) * (ξ^k).re + ∑ k ∈ Finset.Ico 1 q, (ξ^k).re := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [this]; push_cast; ring

lemma chG (a t : ℝ) (M : ℕ) : ∀ j ≤ M + 1, chT a j - Real.cos (j * t) =
    (a - Real.cos t) * (chV a j + 2 * ∑ d ∈ Finset.Icc 1 M, chV a (j-d) * Real.cos (d * t)) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro _; simp [chT, chV]
  | one =>
    intro _
    have : ∑ d ∈ Finset.Icc 1 M, chV a (1-d) * Real.cos (d * t) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have := Finset.mem_Icc.1 hd
      rw [show 1 - d = 0 by omega]; simp [chV]
    rw [this]; simp [chT, chV]
  | more j h1 h2 =>
    intro hj
    have h1 := h1 (by omega)
    have h2 := h2 (by omega)
    have h3 : ∑ d ∈ Finset.Icc 1 M, chV a (j+2-d) * Real.cos (d * t) =
        2 * a * ∑ d ∈ Finset.Icc 1 M, chV a (j+1-d) * Real.cos (d * t)
        - ∑ d ∈ Finset.Icc 1 M, chV a (j-d) * Real.cos (d * t) + Real.cos ((j+1:ℕ) * t) := by
      have : Real.cos ((j+1:ℕ) * t) = ∑ d ∈ Finset.Icc 1 M, if d = j+1 then Real.cos (d * t) else 0 := by
        rw [Finset.sum_ite_eq' (Finset.Icc 1 M) (j+1), if_pos (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
      rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      split_ifs with hd'
      · subst hd'
        rw [show j + 2 - (j+1) = 1 by omega, show j+1-(j+1) = 0 by omega, show j - (j+1) = 0 by omega]
        simp [chV]
      · by_cases hd2 : d ≤ j
        · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd2
          rw [show d + e + 2 - d = e + 2 by omega, show d+e+1-d = e+1 by omega, show d + e - d = e by omega]
          simp only [chV]; ring
        · rw [show j + 2 - d = 0 by omega, show j+1-d = 0 by omega, show j - d = 0 by omega]
          simp [chV]
    have h4 : Real.cos ((j+2:ℕ) * t) = 2 * Real.cos t * Real.cos ((j+1:ℕ) * t) - Real.cos (j * t) := by
      have e1 : ((j+2:ℕ):ℝ) * t = (j+1:ℕ) * t + t := by push_cast; ring
      have e2 : (j:ℝ) * t = (j+1:ℕ) * t - t := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
    rw [h3, h4]
    simp only [chT, chV]
    linear_combination 2 * a * h2 - h1

lemma chV_nonneg (a : ℝ) (ha : 1 ≤ a) (n : ℕ) : 0 ≤ chV a n := by
  have : 0 ≤ chV a n ∧ chV a n ≤ chV a (n+1) := by
    induction n with
    | zero => simp [chV]
    | succ n ih =>
      refine ⟨by linarith, ?_⟩
      simp only [chV]; nlinarith
  exact this.1

lemma chT_one_le (a : ℝ) (ha : 1 ≤ a) (n : ℕ) : 1 ≤ chT a n := by
  have : 1 ≤ chT a n ∧ chT a n ≤ chT a (n+1) := by
    induction n with
    | zero => simp [chT, ha]
    | succ n ih =>
      refine ⟨by linarith, ?_⟩
      simp only [chT]; nlinarith
  exact this.1

lemma chV_cont (n : ℕ) : Continuous (fun a => chV a n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [chV]; fun_prop
  | one => simp only [chV]; fun_prop
  | more n h1 h2 => simp only [chV]; fun_prop

lemma chT_cont (n : ℕ) : Continuous (fun a => chT a n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [chT]; fun_prop
  | one => simp only [chT]; fun_prop
  | more n h1 h2 => simp only [chT]; fun_prop

lemma exists_P (q : ℕ) (hq : 2 ≤ q) : ∃ p : ℕ → ℝ, (∀ d, 0 ≤ p d) ∧
    (∀ t : ℝ, |√(2 - 2 * Real.cos t) *
      (p 0 + 2 * ∑ d ∈ Finset.Icc 1 (q-2), p d * Real.cos (d * t))| ≤ 1) ∧
    (∀ r ∈ Finset.Ico 1 q, p 0 + 2 * ∑ d ∈ Finset.Icc 1 (q-2), p d * Real.cos (d * (2 * Real.pi * r / q))
      = 1 / (2 * Real.sin (Real.pi * r / q))) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsub : ∀ j ∈ Finset.Icc 1 (q-1), (0:ℝ) ≤ (q:ℝ) - j := by
    intro j hj
    have := Finset.mem_Icc.1 hj
    have : (j:ℝ) ≤ q := by exact_mod_cast (by omega : j ≤ q)
    linarith
  have hWpos : ∀ a : ℝ, 1 ≤ a → 0 < chW q a := by
    intro a ha
    have : 0 ≤ ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * chT a j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hsub j hj) (by linarith [chT_one_le a ha j])
    unfold chW; linarith
  have hc0 : ∀ d : ℕ, ∀ a : ℝ, 1 ≤ a → 0 ≤ chC q d a := by
    intro d a ha
    refine div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj => mul_nonneg (hsub j hj) (chV_nonneg a ha _))) (hWpos a ha).le
  have hu : ∀ u : ℝ, 1 ≤ 1 + u^2 := fun u => by nlinarith [sq_nonneg u]
  have hcont : ∀ d : ℕ, Continuous fun u : ℝ => chC q d (1+u^2) := by
    intro d
    have hV := fun n => (chV_cont n).comp (by fun_prop : Continuous fun u : ℝ => 1 + u^2)
    have hT := fun n => (chT_cont n).comp (by fun_prop : Continuous fun u : ℝ => 1 + u^2)
    simp only [Function.comp_def] at hV hT
    refine Continuous.div ?_ ?_ fun u => (hWpos _ (hu u)).ne'
    · exact continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_const.mul (hV _))
    · exact continuous_const.add (continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_const.mul (hT _)))
  set WC : ℝ → ℝ := fun t => q + 2 * ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * Real.cos (j * t) with hWC
  have hWC2 : ∀ t : ℝ, WC t = ‖∑ j ∈ Finset.range q, (Complex.exp (t * Complex.I))^j‖^2 := by
    intro t
    rw [← fejer _ (Complex.norm_exp_ofReal_mul_I t) q, hWC]
    have : Finset.Icc 1 (q-1) = Finset.Ico 1 q := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    simp only [this]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 3; push_cast; ring
  have hWC0 : ∀ t, 0 ≤ WC t := fun t => by rw [hWC2]; positivity
  set F : ℝ → ℝ → ℝ := fun a t => chC q 0 a + 2 * ∑ d ∈ Finset.Icc 1 (q-2), chC q d a * Real.cos (d * t) with hF
  have key : ∀ a : ℝ, 1 ≤ a → ∀ t, (a - Real.cos t) * F a t = 1 - WC t / chW q a := by
    intro a ha t
    have hW := (hWpos a ha).ne'
    have e1 : F a t = (2 * ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * (chV a j + 2 * ∑ d ∈ Finset.Icc 1 (q-2), chV a (j-d) * Real.cos (d * t))) / chW q a := by
      simp only [hF, chC]
      simp only [mul_add, Finset.sum_add_distrib, add_div]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    have e2 : chW q a - WC t = (a - Real.cos t) * (2 * ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * (chV a j + 2 * ∑ d ∈ Finset.Icc 1 (q-2), chV a (j-d) * Real.cos (d * t))) := by
      rw [mul_left_comm, Finset.mul_sum]
      have : chW q a - WC t = 2 * ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * (chT a j - Real.cos (j*t)) := by
        simp only [chW, hWC, mul_sub, Finset.sum_sub_distrib]; ring
      rw [this]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_Icc.1 hj
      rw [chG a t (q-2) j (by omega)]; ring
    rw [e1, ← mul_div_assoc, ← e2, sub_div, div_self hW]
  have hcle : ∀ d ≤ q-2, ∀ a : ℝ, 1 ≤ a → (a - 1) * chC q d a ≤ 1 := by
    intro d hd a ha
    have h1 := key a ha 0
    rw [Real.cos_zero] at h1
    have h2 : chC q d a ≤ F a 0 := by
      simp only [hF, mul_zero, Real.cos_zero, mul_one]
      have hs : 0 ≤ ∑ d ∈ Finset.Icc 1 (q-2), chC q d a := Finset.sum_nonneg fun d _ => hc0 d a ha
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · linarith
      · have := Finset.single_le_sum (f := fun d => chC q d a) (fun d _ => hc0 d a ha) (Finset.mem_Icc.2 ⟨hd0, hd⟩)
        have h0 := hc0 0 a ha
        linarith
    have h3 : 0 ≤ WC 0 / chW q a := div_nonneg (hWC0 0) (hWpos a ha).le
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ a - 1)
    linarith
  have hint : ∀ d ≤ q-2, MeasureTheory.Integrable fun u : ℝ => chC q d (1+u^2) := by
    intro d hd
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn (hcont d).continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
    refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul (2*C+2)) (hcont d).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun u => ?_)
    have h0 := hc0 d _ (hu u)
    rw [Real.norm_of_nonneg h0, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases h : u ∈ Set.Icc (-1:ℝ) 1
    · have h1 := hC u h
      rw [Real.norm_of_nonneg h0] at h1
      have : u^2 ≤ 1 := by nlinarith [h.1, h.2]
      nlinarith
    · have h1 := hcle d hd _ (hu u)
      have h2 : 1 ≤ u^2 := by
        by_contra h3
        exact h (abs_le.1 (by have := (sq_lt_one_iff_abs_lt_one u).1 (not_le.1 h3); exact this.le))
      nlinarith
  have hI : ∀ b : ℝ, 0 < b → MeasureTheory.Integrable (fun u : ℝ => (u^2+b)⁻¹) ∧ ∫ u : ℝ, (u^2+b)⁻¹ = Real.pi / √b := by
    intro b hb
    have hsb : 0 < √b := Real.sqrt_pos.2 hb
    have e : (fun u : ℝ => (u^2+b)⁻¹) = fun u : ℝ => b⁻¹ * (1 + ((√b)⁻¹ * u)^2)⁻¹ := by
      ext u
      rw [mul_pow, inv_pow, Real.sq_sqrt hb.le, ← mul_inv]
      congr 1; field_simp; ring
    rw [e]
    refine ⟨(integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hsb.ne')).const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left (fun v : ℝ => (1+v^2)⁻¹), integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hsb, smul_eq_mul]
    nth_rewrite 1 [← Real.sq_sqrt hb.le]
    field_simp
  set κ : ℝ := 1 / (Real.pi * √2) with hκ
  have hκ0 : 0 < κ := by have := Real.pi_pos; positivity
  have hP : ∀ t : ℝ, κ * (∫ u : ℝ, chC q 0 (1+u^2)) + 2 * ∑ d ∈ Finset.Icc 1 (q-2), (κ * ∫ u : ℝ, chC q d (1+u^2)) * Real.cos (d * t) = κ * ∫ u : ℝ, F (1+u^2) t := by
    intro t
    have i2 : ∀ d ∈ Finset.Icc 1 (q-2), MeasureTheory.Integrable fun u : ℝ => chC q d (1+u^2) * Real.cos (d*t) :=
      fun d hd => (hint d (Finset.mem_Icc.1 hd).2).mul_const _
    simp only [hF]
    rw [MeasureTheory.integral_add (hint 0 (by omega)) ((MeasureTheory.integrable_finset_sum _ i2).const_mul 2), MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ i2]
    simp only [MeasureTheory.integral_mul_const]
    rw [mul_add]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hFint : ∀ t : ℝ, MeasureTheory.Integrable fun u : ℝ => F (1+u^2) t := by
    intro t
    exact (hint 0 (by omega)).add ((MeasureTheory.integrable_finset_sum _ fun d hd => (hint d (Finset.mem_Icc.1 hd).2).mul_const _).const_mul 2)
  have hWle : ∀ a : ℝ, 1 ≤ a → ∀ t, WC t / chW q a ≤ 1 := by
    intro a ha t
    rw [div_le_one (hWpos a ha)]
    simp only [hWC, chW]
    have : ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * Real.cos (j * t) ≤ ∑ j ∈ Finset.Icc 1 (q-1), ((q:ℝ) - j) * chT a j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ((Real.cos_le_one _).trans (chT_one_le a ha j)) (hsub j hj)
    linarith
  have hsq : ∀ t : ℝ, Real.cos t < 1 → √(2 - 2 * Real.cos t) * (κ * (Real.pi / √(1 - Real.cos t))) = 1 := by
    intro t ht
    rw [show 2 - 2 * Real.cos t = 2 * (1 - Real.cos t) by ring, Real.sqrt_mul (by norm_num), hκ]
    have h1 : 0 < √(1 - Real.cos t) := Real.sqrt_pos.2 (by linarith)
    have h2 : 0 < √(2:ℝ) := by positivity
    have := Real.pi_pos
    field_simp
  refine ⟨fun d => κ * ∫ u : ℝ, chC q d (1+u^2), fun d => mul_nonneg hκ0.le (MeasureTheory.integral_nonneg fun u => hc0 d _ (hu u)), fun t => ?_, fun r hr => ?_⟩
  · simp only
    rw [hP]
    rcases (Real.cos_le_one t).lt_or_eq with ht | ht
    · have hb : 0 < 1 - Real.cos t := by linarith
      have hF0 : ∀ u : ℝ, 0 ≤ F (1+u^2) t := by
        intro u
        have h1 := key _ (hu u) t
        have h2 := hWle _ (hu u) t
        have h3 : 0 < 1 + u^2 - Real.cos t := by nlinarith [sq_nonneg u]
        exact nonneg_of_mul_nonneg_right (by rw [h1]; linarith) h3
      have hF1 : ∀ u : ℝ, F (1+u^2) t ≤ (u^2 + (1 - Real.cos t))⁻¹ := by
        intro u
        have h1 := key _ (hu u) t
        have h2 : 0 ≤ WC t / chW q (1+u^2) := div_nonneg (hWC0 t) (hWpos _ (hu u)).le
        have h3 : 0 < 1 + u^2 - Real.cos t := by nlinarith [sq_nonneg u]
        rw [show u^2 + (1 - Real.cos t) = 1 + u^2 - Real.cos t by ring, ← one_div, le_div_iff₀ h3, mul_comm]
        linarith
      have h4 : ∫ u : ℝ, F (1+u^2) t ≤ Real.pi / √(1 - Real.cos t) := by
        rw [← (hI _ hb).2]
        exact MeasureTheory.integral_mono (hFint t) (hI _ hb).1 hF1
      have h5 : 0 ≤ ∫ u : ℝ, F (1+u^2) t := MeasureTheory.integral_nonneg hF0
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ (hsq t ht).le
      gcongr
    · rw [ht]; norm_num
  · simp only
    rw [hP]
    have hr := Finset.mem_Ico.1 hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr.1
    have hrq : (r:ℝ) < q := by exact_mod_cast hr.2
    have hπ := Real.pi_pos
    set t : ℝ := 2 * Real.pi * r / q with ht
    have ht2 : t = 2 * (Real.pi * r / q) := by rw [ht]; ring
    have hs : 0 < Real.sin (Real.pi * r / q) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ hq0]; nlinarith
    have hct : Real.cos t = 1 - 2 * Real.sin (Real.pi * r / q)^2 := by
      rw [ht2, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * r / q)]
    have hlt : Real.cos t < 1 := by rw [hct]; nlinarith
    have hz : WC t = 0 := by
      rw [hWC2]
      have hne : Complex.exp (t * Complex.I) ≠ 1 := by
        intro h
        have := congrArg Complex.re h
        rw [Complex.exp_ofReal_mul_I_re] at this
        simp at this; linarith
      have hp : Complex.exp (t * Complex.I)^q = 1 := by
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
        refine ⟨r, ?_⟩
        rw [ht]; push_cast
        have : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
        field_simp
      have := mul_neg_geom_sum (Complex.exp (t * Complex.I)) q
      rw [hp, sub_self] at this
      rw [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))]; simp
    have hFe : ∀ u : ℝ, F (1+u^2) t = (u^2 + (1 - Real.cos t))⁻¹ := by
      intro u
      have h1 := key _ (hu u) t
      rw [hz, zero_div, sub_zero] at h1
      rw [show u^2 + (1 - Real.cos t) = 1 + u^2 - Real.cos t by ring]
      exact eq_inv_of_mul_eq_one_right h1
    simp only [hFe]
    rw [(hI _ (by linarith)).2]
    have h1 := hsq t hlt
    have h2 : √(2 - 2 * Real.cos t) = 2 * Real.sin (Real.pi * r / q) := by
      rw [hct, show 2 - 2 * (1 - 2 * Real.sin (Real.pi * r / q)^2) = (2 * Real.sin (Real.pi * r / q))^2 by ring, Real.sqrt_sq (by positivity)]
    rw [h2] at h1
    rw [eq_div_iff (by positivity)]
    linarith

lemma P_diag (q : ℕ) (hq : 2 ≤ q) (p : ℕ → ℝ)
    (h : ∀ r ∈ Finset.Ico 1 q, p 0 + 2 * ∑ d ∈ Finset.Icc 1 (q-2), p d * Real.cos (d * (2 * Real.pi * r / q))
      = 1 / (2 * Real.sin (Real.pi * r / q))) :
    q * p 0 - (p 0 + 2 * ∑ d ∈ Finset.Icc 1 (q-2), p d) = 2 * DD q := by
  have hc : ∀ d ∈ Finset.Icc 1 (q-2), ∑ r ∈ Finset.Ico 1 q, Real.cos (d * (2 * Real.pi * r / q)) = -1 := by
    intro d hd
    have hd := Finset.mem_Icc.1 hd
    have hp := Complex.isPrimitiveRoot_exp q (by omega)
    set η := Complex.exp (2 * Real.pi * Complex.I / q) with hη
    have h1 : η^d ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have h2 : ∑ r ∈ Finset.range q, (η^d)^r = 0 := by
      have := mul_neg_geom_sum (η^d) q
      rw [← pow_mul, mul_comm d q, pow_mul, hp.pow_eq_one, one_pow, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm h1))
    have h3 := congrArg Complex.re h2
    rw [Complex.re_sum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h3
    have h4 : ∑ r ∈ Finset.Ico 1 q, ((η^d)^r).re = ∑ r ∈ Finset.Ico 1 q, Real.cos (d * (2 * Real.pi * r / q)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_mul, hη, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
      congr 2
      push_cast; field_simp
    simp only [zero_add] at h3
    rw [h4] at h3
    simp at h3
    linarith
  have h1 := Finset.sum_congr rfl h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at h1
  simp only [← Finset.mul_sum] at h1
  have h6 : ∑ d ∈ Finset.Icc 1 (q-2), p d * ∑ r ∈ Finset.Ico 1 q, Real.cos (d * (2 * Real.pi * r / q)) = ∑ d ∈ Finset.Icc 1 (q-2), p d * (-1) :=
    Finset.sum_congr rfl fun d hd => by rw [hc d hd]
  rw [h6] at h1
  have h5 : ∑ r ∈ Finset.Ico 1 q, 1 / (2 * Real.sin (Real.pi * r / q)) = 2 * DD q := by
    unfold DD
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_div, one_div, mul_inv]; ring
  rw [h5] at h1
  rw [← h1, ← Finset.sum_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega)]
  push_cast; ring

lemma pars (M : ℕ) [NeZero M] (g : ZMod M → ℂ) :
    ∑ j : ZMod M, ‖∑ x, ZMod.stdAddChar (x * j) * g x‖^2 = M * ∑ x, ‖g x‖^2 := by
  have h : ((∑ j : ZMod M, ‖∑ x, ZMod.stdAddChar (x * j) * g x‖^2 : ℝ) : ℂ) = ((M * ∑ x, ‖g x‖^2 : ℝ) : ℂ) := by
    push_cast
    have e : ∀ w : ℂ, ((‖w‖:ℂ))^2 = w * (starRingEnd ℂ) w := fun w => (Complex.mul_conj' w).symm
    simp only [e]
    calc _ = ∑ j : ZMod M, ∑ x, ∑ y, (g x * (starRingEnd ℂ) (g y)) * ZMod.stdAddChar (j * (x - y)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, show j * (x - y) = x * j + -(y * j) by ring, AddChar.map_add_eq_mul]
          ring
      _ = ∑ x, ∑ y, (g x * (starRingEnd ℂ) (g y)) * ∑ j : ZMod M, ZMod.stdAddChar (j * (x - y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
      _ = _ := by
          simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), sub_eq_zero, ZMod.card]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp; ring
          · intro y _ hy; rw [if_neg (Ne.symm hy)]; simp
          · simp
  exact_mod_cast h

lemma op_bound (M : ℕ) [NeZero M] (n : ℕ) (p : ℕ → ℝ)
    (h : ∀ t : ℝ, |√(2 - 2 * Real.cos t) *
      (p 0 + 2 * ∑ d ∈ Finset.Icc 1 n, p d * Real.cos (d * t))| ≤ 1) (f : ZMod M → ℂ) :
    ∑ x, ‖(p 0 : ℂ) * (f x - f (x-1)) + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) *
      ((f (x+d) - f (x+d-1)) + (f (x-d) - f (x-d-1)))‖^2 ≤ ∑ x, ‖f x‖^2 := by
  have hM : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  refine le_of_mul_le_mul_left ?_ hM
  rw [← pars, ← pars]
  refine Finset.sum_le_sum fun j _ => ?_
  set H := ∑ x, ZMod.stdAddChar (x * j) * f x with hH
  have hs : ∀ c : ZMod M, ∑ x, ZMod.stdAddChar (x * j) * f (x + c) = ZMod.stdAddChar (-(c * j)) * H := by
    intro c
    have : H = ∑ x, ZMod.stdAddChar ((x + c) * j) * f (x + c) := by
      rw [hH]; exact (Equiv.sum_comp (Equiv.addRight c) (fun x => ZMod.stdAddChar (x * j) * f x)).symm
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, show -(c * j) + (x + c) * j = x * j by ring]
  have ma : ∀ (y : ZMod M) (b c : ℂ), ZMod.stdAddChar y * (b + c) = ZMod.stdAddChar y * b + ZMod.stdAddChar y * c :=
    fun _ _ _ => mul_add _ _ _
  have h1 : ∑ x, ZMod.stdAddChar (x * j) * ((p 0 : ℂ) * (f x - f (x-1)) + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) *
      ((f (x+d) - f (x+d-1)) + (f (x-d) - f (x-d-1)))) =
      (p 0 : ℂ) * (∑ x, ZMod.stdAddChar (x * j) * f x - ∑ x, ZMod.stdAddChar (x * j) * f (x + (-1))) + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) *
      ((∑ x, ZMod.stdAddChar (x * j) * f (x+d) - ∑ x, ZMod.stdAddChar (x * j) * f (x+(d-1))) + (∑ x, ZMod.stdAddChar (x * j) * f (x+(-d)) - ∑ x, ZMod.stdAddChar (x * j) * f (x+(-d-1)))) := by
    simp only [ma, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sub_eq_add_neg]; ring
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show x + ((d:ZMod M) - 1) = x + d - 1 by ring, show x + (-(d:ZMod M) - 1) = x - d - 1 by ring, ← sub_eq_add_neg]; ring
  rw [h1]
  simp only [hs, ← hH]
  clear_value H
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff (ZMod.stdAddChar j)).1 (AddChar.norm_apply _ _)
  have hd : ∀ d : ℕ, (ZMod.stdAddChar ((d : ZMod M) * j) : ℂ) + ZMod.stdAddChar (-((d : ZMod M) * j)) = ((2 * Real.cos (d * t) : ℝ) : ℂ) := by
    intro d
    rw [← nsmul_eq_mul, AddChar.map_neg_eq_conj, AddChar.map_nsmul_eq_pow, ← ht, ← Complex.exp_nat_mul, ← Complex.exp_conj]
    push_cast
    rw [Complex.two_cos]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    congr 2 <;> ring
  have h2 : (p 0 : ℂ) * (H - ZMod.stdAddChar (-(-1 * j)) * H) + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) *
      ((ZMod.stdAddChar (-((d : ZMod M) * j)) * H - ZMod.stdAddChar (-(((d : ZMod M) - 1) * j)) * H) + (ZMod.stdAddChar (-(-(d : ZMod M) * j)) * H - ZMod.stdAddChar (-((-(d : ZMod M) - 1) * j)) * H))
      = (1 - ZMod.stdAddChar j) * ((p 0 + 2 * ∑ d ∈ Finset.Icc 1 n, p d * Real.cos (d * t) : ℝ) : ℂ) * H := by
    push_cast
    rw [mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [show -(-1 * j) = j by ring]; ring
    · refine Finset.sum_congr rfl fun d _ => ?_
      have := hd d
      push_cast at this
      rw [show 2 * ((p d : ℂ) * Complex.cos (d * t)) = p d * (2 * Complex.cos (d * t)) by ring, ← this,
        show -(((d : ZMod M) - 1) * j) = j + -((d : ZMod M) * j) by ring, show -(-(d : ZMod M) * j) = d * j by ring,
        show -((-(d : ZMod M) - 1) * j) = j + d * j by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
  rw [h2, norm_mul]
  have h3 : ‖(1 - ZMod.stdAddChar j : ℂ)‖ = √(2 - 2 * Real.cos t) := by
    rw [← ht, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h4 : ‖(1 - ZMod.stdAddChar j) * ((p 0 + 2 * ∑ d ∈ Finset.Icc 1 n, p d * Real.cos (d * t) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, h3, Complex.norm_real, Real.norm_eq_abs]
    have := h t
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  have h5 : ‖(1 - ZMod.stdAddChar j) * ((p 0 + 2 * ∑ d ∈ Finset.Icc 1 n, p d * Real.cos (d * t) : ℝ) : ℂ)‖ * ‖H‖ ≤ ‖H‖ := mul_le_of_le_one_left (norm_nonneg _) h4
  gcongr

lemma kern (q : ℕ) (hq : 2 ≤ q) (p : ℕ → ℝ) (hp : ∀ d, 0 ≤ p d) (n : ℕ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (a b : ℕ → ℂ) (ha : ∀ d, ‖a d‖ = 1) (hb : ∀ d, ‖b d‖ = 1) :
    q * p 0 - (p 0 + 2 * ∑ d ∈ Finset.Icc 1 n, p d) ≤
      2 * ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * ‖(p 0 : ℂ) * ζ^k + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) * (a d^k + b d^k)‖ := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set c := (starRingEnd ℂ) ζ with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, Complex.norm_conj, hζ]
  have hzc : ζ * c = 1 := by rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
  set Q : ℂ → ℝ := fun ξ => ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * (ξ^k).re with hQ
  have hK : ∀ ξ : ℂ, ‖ξ‖ = 1 → 1 + 2 * Q ξ = ‖∑ j ∈ Finset.range q, ξ^j‖^2 / q := by
    intro ξ h
    rw [← fejer ξ h q, add_div, div_self hq0.ne', mul_div_assoc, Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have hK1 : 1 + 2 * Q 1 = q := by
    rw [hK 1 (by simp)]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    field_simp
  have hK0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → 0 ≤ 1 + 2 * Q ξ := fun ξ h => by rw [hK ξ h]; positivity
  have h1 : 0 ≤ ∑ d ∈ Finset.Icc 1 n, p d * ((1 + 2 * Q (a d * c)) + (1 + 2 * Q (b d * c))) := by
    refine Finset.sum_nonneg fun d _ => mul_nonneg (hp d) (add_nonneg (hK0 _ ?_) (hK0 _ ?_))
    · rw [norm_mul, ha, hc1, one_mul]
    · rw [norm_mul, hb, hc1, one_mul]
  have h2 : ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * (c^k * ((p 0 : ℂ) * ζ^k + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) * (a d^k + b d^k))).re
      = p 0 * Q 1 + ∑ d ∈ Finset.Icc 1 n, p d * (Q (a d * c) + Q (b d * c)) := by
    have e : ∀ k, (c^k * ((p 0 : ℂ) * ζ^k + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) * (a d^k + b d^k))).re =
        p 0 * ((1:ℂ)^k).re + ∑ d ∈ Finset.Icc 1 n, p d * (((a d * c)^k).re + ((b d * c)^k).re) := by
      intro k
      have : c^k * ((p 0 : ℂ) * ζ^k + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) * (a d^k + b d^k)) =
          (p 0 : ℂ) * (1:ℂ)^k + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) * ((a d * c)^k + (b d * c)^k) := by
        rw [← hzc, mul_add, Finset.mul_sum]
        congr 1
        · rw [mul_pow]; ring
        · refine Finset.sum_congr rfl fun d _ => ?_
          rw [mul_pow, mul_pow]; ring
      rw [this, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
      simp only [Complex.re_ofReal_mul, Complex.add_re]
    simp only [e, hQ, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun k _ => mul_add _ _ _), Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
      ring
  have h3 : ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * (c^k * ((p 0 : ℂ) * ζ^k + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) * (a d^k + b d^k))).re
      ≤ ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * ‖(p 0 : ℂ) * ζ^k + ∑ d ∈ Finset.Icc 1 n, (p d : ℂ) * (a d^k + b d^k)‖ := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_Ico.1 hk
    have h3 : (k:ℝ)/q ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk.2.le) hq0.le
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, hc1, one_pow, one_mul]
  have h4 : ∑ d ∈ Finset.Icc 1 n, p d * ((1 + 2 * Q (a d * c)) + (1 + 2 * Q (b d * c))) =
      2 * ∑ d ∈ Finset.Icc 1 n, p d + 2 * ∑ d ∈ Finset.Icc 1 n, p d * (Q (a d * c) + Q (b d * c)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have h5 : (q:ℝ) * p 0 = p 0 + 2 * (p 0 * Q 1) := by rw [← hK1]; ring
  linarith

lemma lower_fin (q : ℕ) (hq : 2 ≤ q) (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) (u : ℕ → ℕ → ℂ)
    (hu : ∀ k m, u k (m+1) - u k m = z m ^ k) (B : ℕ → ℝ)
    (hB : ∀ k ∈ Finset.Ico 1 q, ∀ m, ‖u k m‖ ≤ B k) (N : ℕ) :
    N * DD q ≤ (N + 2 * q : ℝ) * ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * B k := by
  obtain ⟨p, hp0, hp1, hp2⟩ := exists_P q hq
  have hdiag := P_diag q hq p hp2
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set M := N + 2 * q with hM
  haveI : NeZero M := ⟨by omega⟩
  set f : ℕ → ZMod M → ℂ := fun k x => u k x.val with hf
  have hfm : ∀ k m, m < M → f k (m : ZMod M) = u k m := by
    intro k m hm
    simp only [hf]; rw [ZMod.val_natCast_of_lt hm]
  set V : ℕ → ZMod M → ℂ := fun k x => (p 0 : ℂ) * (f k x - f k (x-1)) + ∑ d ∈ Finset.Icc 1 (q-2), (p d : ℂ) *
      ((f k (x+d) - f k (x+d-1)) + (f k (x-d) - f k (x-d-1))) with hV
  have hB0 : ∀ k ∈ Finset.Ico 1 q, 0 ≤ B k := fun k hk => (norm_nonneg _).trans (hB k hk 0)
  have hVb : ∀ k ∈ Finset.Ico 1 q, ∑ x, ‖V k x‖^2 ≤ M * B k^2 := by
    intro k hk
    refine (op_bound M (q-2) p hp1 (f k)).trans ?_
    calc ∑ x, ‖f k x‖^2 ≤ ∑ x : ZMod M, B k^2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hB k hk _) 2
      _ = M * B k^2 := by simp [ZMod.card]
  have hinj : Set.InjOn (fun j : ℕ => ((j + q : ℕ) : ZMod M)) (Finset.range N : Set ℕ) := by
    intro a ha b hb hab
    have ha : a < N := by simpa using ha
    have hb : b < N := by simpa using hb
    have := congrArg ZMod.val hab
    simp only at this
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    omega
  have hVs : ∀ k ∈ Finset.Ico 1 q, ∑ j ∈ Finset.range N, ‖V k ((j + q : ℕ) : ZMod M)‖ ≤ M * B k := by
    intro k hk
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun j => ‖V k ((j + q : ℕ) : ZMod M)‖)
    have h2 : ∑ j ∈ Finset.range N, ‖V k ((j + q : ℕ) : ZMod M)‖^2 ≤ ∑ x, ‖V k x‖^2 := by
      rw [← Finset.sum_image (f := fun x => ‖V k x‖^2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    have h3 := hVb k hk
    have hNM : (N:ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
    have hN0 : (0:ℝ) ≤ N := by positivity
    rw [Finset.card_range] at h1
    have h4 : (∑ j ∈ Finset.range N, ‖V k ((j + q : ℕ) : ZMod M)‖)^2 ≤ (M * B k)^2 := by
      calc _ ≤ _ := h1
        _ ≤ (N:ℝ) * (M * B k^2) := mul_le_mul_of_nonneg_left (h2.trans h3) hN0
        _ ≤ (M:ℝ) * (M * B k^2) := by gcongr
        _ = _ := by ring
    exact le_of_abs_le (abs_le_of_sq_le_sq h4 (mul_nonneg (by positivity) (hB0 k hk)))
  have hVe : ∀ k, ∀ j ∈ Finset.range N, V k ((j + q : ℕ) : ZMod M) = (p 0 : ℂ) * z (j+q-1)^k + ∑ d ∈ Finset.Icc 1 (q-2), (p d : ℂ) * (z (j+q+d-1)^k + z (j+q-d-1)^k) := by
    intro k j hj
    have hj := Finset.mem_range.1 hj
    have hdiff : ∀ m, 1 ≤ m → m < M → f k (m : ZMod M) - f k ((m : ZMod M) - 1) = z (m-1)^k := by
      intro m h1 h2
      have e : (m : ZMod M) - 1 = ((m-1 : ℕ) : ZMod M) := by rw [Nat.cast_sub h1]; simp
      rw [e, hfm k m h2, hfm k (m-1) (by omega), ← hu k (m-1), show m - 1 + 1 = m by omega]
    simp only [hV]
    rw [hdiff _ (by omega) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd := Finset.mem_Icc.1 hd
    have e1 : ((j + q : ℕ) : ZMod M) + (d : ZMod M) = ((j + q + d : ℕ) : ZMod M) := by push_cast; ring
    have e2 : ((j + q : ℕ) : ZMod M) - (d : ZMod M) = ((j + q - d : ℕ) : ZMod M) := by rw [Nat.cast_sub (by omega : d ≤ j + q)]
    rw [e1, e2, hdiff _ (by omega) (by omega), hdiff _ (by omega) (by omega)]
  have hpt : ∀ j ∈ Finset.range N, DD q ≤ ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * ‖V k ((j + q : ℕ) : ZMod M)‖ := by
    intro j hj
    have := kern q hq p hp0 (q-2) (z (j+q-1)) (hz _) (fun d => z (j+q+d-1)) (fun d => z (j+q-d-1)) (fun _ => hz _) (fun _ => hz _)
    rw [hdiag] at this
    simp only [fun k => hVe k j hj]
    linarith
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_comm] at h1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h2 := hVs k hk
  have hk' := Finset.mem_Ico.1 hk
  have h3 : (k:ℝ)/q ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk'.2.le) hq0.le
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - k/q)
  refine h4.trans (le_of_eq ?_)
  rw [hM]; push_cast; ring

lemma lower_w (q : ℕ) (hq : 2 ≤ q) (z : ℕ → ℂ) (hz : IsUnitSequence z) :
    ENNReal.ofReal (DD q) ≤ ∑ k ∈ Finset.Ico 1 q,
          ENNReal.ofReal (1 - (k : ℝ) / (q : ℝ)) * prefixLimsup z k := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hwpos : ∀ k ∈ Finset.Ico 1 q, 0 < 1 - (k:ℝ)/q := by
    intro k hk
    have hk := Finset.mem_Ico.1 hk
    have : (k:ℝ)/q < 1 := by rw [div_lt_one hq0]; exact_mod_cast hk.2
    linarith
  by_cases htop : ∃ k ∈ Finset.Ico 1 q, prefixLimsup z k = ⊤
  · obtain ⟨k, hk, h⟩ := htop
    refine le_trans le_top (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => bot_le) hk))
    rw [h, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (hwpos k hk)).ne'
  push Not at htop
  set L : ℕ → ℝ := fun k => (prefixLimsup z k).toReal with hL
  have hLe : ∀ k ∈ Finset.Ico 1 q, ENNReal.ofReal (1 - (k : ℝ) / (q : ℝ)) * prefixLimsup z k = ENNReal.ofReal ((1 - (k:ℝ)/q) * L k) := by
    intro k hk
    rw [ENNReal.ofReal_mul (hwpos k hk).le, hL, ENNReal.ofReal_toReal (htop k hk)]
  rw [Finset.sum_congr rfl hLe, ← ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (hwpos k hk).le ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have hmain : ∀ ε : ℝ, 0 < ε → DD q ≤ ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * (L k + ε) := by
    intro ε hε
    have hev : ∀ᶠ m in atTop, ∀ k ∈ Finset.Ico 1 q, prefixMagnitude z k m < ENNReal.ofReal (L k + ε) := by
      rw [Filter.eventually_all_finset]
      intro k hk
      refine Filter.eventually_lt_of_limsup_lt ?_ (by isBoundedDefault)
      change prefixLimsup z k < _
      rw [ENNReal.lt_ofReal_iff_toReal_lt (htop k hk)]
      linarith
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hev
    set W := ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * (L k + ε) with hW
    have hfin : ∀ N : ℕ, N * DD q ≤ (N + 2 * q : ℝ) * W := by
      intro N
      refine lower_fin q hq (fun j => z (J + j)) (fun j => hz _) (fun k m => ∑ j ∈ Finset.range (J + m), z j^k) ?_ (fun k => L k + ε) ?_ N
      · intro k m
        rw [← add_assoc, Finset.sum_range_succ]; ring
      · intro k hk m
        have h1 := hJ (J + m) (by omega) k hk
        unfold prefixMagnitude at h1
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).1 h1).le
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * q * W / (DD q - W))
    rw [div_lt_iff₀ (by linarith)] at hN
    have := hfin N
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := hmain (ε / q) (by positivity)
  refine h1.trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  gcongr
  calc ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * (ε / q) ≤ ∑ k ∈ Finset.Ico 1 q, ε / q := by
        refine Finset.sum_le_sum fun k hk => ?_
        have : 0 ≤ (k:ℝ)/q := by positivity
        exact mul_le_of_le_one_left (by positivity) (by linarith)
    _ = ((q-1:ℕ):ℝ) * (ε / q) := by simp
    _ ≤ q * (ε / q) := by
        gcongr
        exact_mod_cast (by omega : q - 1 ≤ q)
    _ = ε := by field_simp

lemma unit_sum (w : ℂ) : ∃ L : List ℂ, (∀ x ∈ L, ‖x‖ = 1) ∧ L.sum = w := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (norm_nonneg _) hn
  set α := Real.arccos (‖w‖/(2*n)) with hα
  have hx : ‖w‖/(2*n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hx0 : 0 ≤ ‖w‖/(2*n) := by positivity
  have hc : Real.cos α = ‖w‖/(2*n) := Real.cos_arccos (by linarith) hx
  refine ⟨List.replicate n (Complex.exp ((w.arg + α : ℝ) * Complex.I)) ++ List.replicate n (Complex.exp ((w.arg - α : ℝ) * Complex.I)), ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx <;> rw [List.eq_of_mem_replicate hx, Complex.norm_exp_ofReal_mul_I]
  · rw [List.sum_append, List.sum_replicate, List.sum_replicate, ← smul_add]
    have h1 : Complex.exp ((w.arg + α : ℝ) * Complex.I) + Complex.exp ((w.arg - α : ℝ) * Complex.I) = Complex.exp (w.arg * Complex.I) * (2 * Real.cos α : ℝ) := by
      push_cast
      rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> ring
    rw [h1, hc, nsmul_eq_mul]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    push_cast
    have : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    field_simp

lemma gon (k : ℕ) (hk : 1 ≤ k) (L : List ℂ) (hL : ∀ x ∈ L, ‖x‖ = 1) : ∃ L' : List ℂ, (∀ x ∈ L', ‖x‖ = 1) ∧
    (∀ l ∈ Finset.Ico 1 k, (L'.map (fun x => x^l)).sum = 0) ∧ (L'.map (fun x => x^k)).sum = k * L.sum := by
  induction L with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons η L ih =>
    obtain ⟨L', h1, h2, h3⟩ := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq η (show 0 < k by omega)
    have hρ1 : ‖ρ‖ = 1 := by
      have := hL η (by simp)
      rw [← hρ, norm_pow] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
    have hp := Complex.isPrimitiveRoot_exp k (by omega)
    set μ := Complex.exp (2 * Real.pi * Complex.I / k)
    have hμ : ‖μ‖ = 1 := hp.norm'_eq_one (by omega)
    have hs : ∀ l, (((List.range k).map (fun j => ρ * μ^j)).map (fun x => x^l)).sum = ρ^l * ∑ j ∈ Finset.range k, (μ^l)^j := by
      intro l
      rw [List.map_map, Finset.mul_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp, mul_pow]; ring
    refine ⟨(List.range k).map (fun j => ρ * μ^j) ++ L', ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        rw [norm_mul, norm_pow, hμ, hρ1]; simp
      · exact h1 x hx
    · intro l hl
      have hl' := Finset.mem_Ico.1 hl
      rw [List.map_append, List.sum_append, h2 l hl, hs]
      have hh1 : μ^l ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have := mul_neg_geom_sum (μ^l) k
      rw [← pow_mul, mul_comm l k, pow_mul, hp.pow_eq_one, one_pow, sub_self] at this
      rw [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hh1))]; simp
    · rw [List.map_append, List.sum_append, h3, hs, hp.pow_eq_one, hρ, List.sum_cons]; simp; ring

lemma moments (n : ℕ) (v : ℕ → ℂ) : ∃ L : List ℂ, (∀ x ∈ L, ‖x‖ = 1) ∧
    ∀ k ∈ Finset.Icc 1 n, (L.map (fun x => x^k)).sum = v k := by
  induction n with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨L, h1, h2⟩ := ih
    obtain ⟨A, hA, hA2⟩ := unit_sum ((v (n+1) - (L.map (fun x => x^(n+1))).sum) / (n+1:ℕ))
    obtain ⟨L', h3, h4, h5⟩ := gon (n+1) (by omega) A hA
    refine ⟨L ++ L', ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      exacts [h1 x hx, h3 x hx]
    · intro k hk
      have hk := Finset.mem_Icc.1 hk
      rw [List.map_append, List.sum_append]
      rcases Nat.lt_or_ge n k with h | h
      · obtain rfl : k = n+1 := by omega
        rw [h5, hA2]
        have : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
        field_simp; ring
      · rw [h2 k (Finset.mem_Icc.2 ⟨hk.1, h⟩), h4 k (Finset.mem_Ico.2 ⟨hk.1, by omega⟩), add_zero]

lemma attain (q : ℕ) (hq : 2 ≤ q) : ∃ z : ℕ → ℂ, IsUnitSequence z ∧ ∀ k ∈ Finset.Ico 1 q,
    prefixLimsup z k = ENNReal.ofReal (1 / (2 * Real.sin (Real.pi * k / q))) := by
  have hp := Complex.isPrimitiveRoot_exp q (by omega)
  set η := Complex.exp (2 * Real.pi * Complex.I / q) with hη
  have hη1 : ‖η‖ = 1 := hp.norm'_eq_one (by omega)
  obtain ⟨L, hL, hL2⟩ := moments (q-1) (fun k => 1 / (η^k - 1))
  have hsum : ∀ (k : ℕ) (L : List ℂ), ∑ j ∈ Finset.range L.length, (L.getD j 1)^k = (L.map (fun x => x^k)).sum := by
    intro k L
    induction L with
    | nil => simp
    | cons a L ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; simp
  refine ⟨fun j => if j < L.length then L.getD j 1 else η^(j - L.length), ?_, ?_⟩
  · intro j
    simp only
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ h]; exact hL _ (List.getElem_mem h)
    · rw [norm_pow, hη1, one_pow]
  · intro k hk
    have hk := Finset.mem_Ico.1 hk
    have hne : η^k ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hnorm : ‖η^k - 1‖ = 2 * Real.sin (Real.pi * k / q) := by
      have h1 := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * k / q)
      have h2 : Complex.exp (Complex.I * (2 * Real.pi * k / q : ℝ)) = η^k := by
        rw [hη, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [h2] at h1
      rw [h1, show 2 * Real.pi * k / q / 2 = Real.pi * k / q by ring, Real.norm_of_nonneg]
      have : 0 ≤ Real.sin (Real.pi * k / q) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; positivity)
        have : (k:ℝ) ≤ q := by exact_mod_cast hk.2.le
        rw [div_le_iff₀ hq0]; nlinarith [Real.pi_pos]
      linarith
    unfold prefixLimsup
    rw [← hnorm, ← Filter.limsup_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal (1 / ‖η^k - 1‖))]
    refine Filter.limsup_congr ?_
    filter_upwards [eventually_ge_atTop L.length] with m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    unfold prefixMagnitude
    congr 1
    rw [Finset.sum_range_add]
    have e1 : ∑ x ∈ Finset.range L.length, (if x < L.length then L.getD x 1 else η^(x - L.length))^k = 1 / (η^k - 1) := by
      rw [← hL2 k (Finset.mem_Icc.2 ⟨hk.1, by omega⟩), ← hsum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_pos (Finset.mem_range.1 hx)]
    have e2 : ∑ x ∈ Finset.range m, (if L.length + x < L.length then L.getD (L.length + x) 1 else η^(L.length + x - L.length))^k = ((η^k)^m - 1) / (η^k - 1) := by
      rw [← geom_sum_eq hne]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg (by omega), Nat.add_sub_cancel_left, ← pow_mul, ← pow_mul, mul_comm]
    rw [e1, e2, ← add_div, add_sub_cancel, norm_div, norm_pow, norm_pow, hη1, one_pow, one_pow]

lemma sum_w (q : ℕ) (hq : 2 ≤ q) : ∑ k ∈ Finset.Ico 1 q,
    (1 - (k:ℝ)/q) * (1 / (2 * Real.sin (Real.pi * k / q))) = DD q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h5 : ∑ r ∈ Finset.Ico 1 q, 1 / (2 * Real.sin (Real.pi * r / q)) = 2 * DD q := by
    unfold DD
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_div, one_div, mul_inv]; ring
  have h1 := Finset.sum_Ico_reflect (fun k : ℕ => (1 - (k:ℝ)/q) * (1 / (2 * Real.sin (Real.pi * k / q)))) 1 (show q ≤ q + 1 by omega)
  rw [show q + 1 - q = 1 by omega, show q + 1 - 1 = q by omega] at h1
  have h2 : ∑ j ∈ Finset.Ico 1 q, (1 - ((q-j:ℕ):ℝ)/q) * (1 / (2 * Real.sin (Real.pi * (q-j:ℕ) / q))) = ∑ j ∈ Finset.Ico 1 q, ((j:ℝ)/q) * (1 / (2 * Real.sin (Real.pi * j / q))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_Ico.1 hj
    rw [Nat.cast_sub hj.2.le, show Real.pi * ((q:ℝ) - j) / q = Real.pi - Real.pi * j / q by field_simp, Real.sin_pi_sub]
    congr 1; field_simp; ring
  rw [h2] at h1
  have h3 : ∑ k ∈ Finset.Ico 1 q, (1 - (k:ℝ)/q) * (1 / (2 * Real.sin (Real.pi * k / q))) + ∑ j ∈ Finset.Ico 1 q, ((j:ℝ)/q) * (1 / (2 * Real.sin (Real.pi * j / q))) = 2 * DD q := by
    rw [← h5, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    ring
  linarith

lemma DD_lower (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) / (2 * Real.pi) * (Real.log n - Real.log 2) ≤ DD (n+1) := by
  have hπ := Real.pi_pos
  set q := n + 1 with hq
  have hq0 : (0:ℝ) < q := by positivity
  set m := n / 2 with hm
  set f : ℕ → ℝ := fun r => 1 / Real.sin (Real.pi * r / q) with hf
  have hspos : ∀ r ∈ Finset.Ico 1 q, 0 < Real.sin (Real.pi * r / q) := by
    intro r hr
    have hr := Finset.mem_Ico.1 hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr.1
    have hrq : (r:ℝ) < q := by exact_mod_cast hr.2
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hq0]; nlinarith
  have h1 := Finset.sum_Ico_reflect f 1 (show m + 1 ≤ q + 1 by omega)
  rw [show q + 1 - (m+1) = q - m by omega, show q + 1 - 1 = q by omega] at h1
  have h2 : ∑ j ∈ Finset.Ico 1 (m+1), f (q - j) = ∑ j ∈ Finset.Ico 1 (m+1), f j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_Ico.1 hj
    simp only [hf]
    rw [Nat.cast_sub (by omega), show Real.pi * ((q:ℝ) - j) / q = Real.pi - Real.pi * j / q by field_simp, Real.sin_pi_sub]
  have h3 : ∑ j ∈ Finset.Ico (q-m) q, f j ≤ ∑ j ∈ Finset.Ico (m+1) q, f j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega)) fun j hj _ => ?_
    have hj := Finset.mem_Ico.1 hj
    exact (one_div_pos.2 (hspos j (Finset.mem_Ico.2 ⟨by omega, hj.2⟩))).le
  have h4 := Finset.sum_Ico_consecutive f (show 1 ≤ m + 1 by omega) (show m + 1 ≤ q by omega)
  have h5 : (q:ℝ) / Real.pi * ∑ j ∈ Finset.Icc 1 m, ((j:ℝ))⁻¹ ≤ ∑ j ∈ Finset.Ico 1 (m+1), f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_Icc.1 hj
    have hj0 : (0:ℝ) < j := by exact_mod_cast hj.1
    have := hspos j (Finset.mem_Ico.2 ⟨hj.1, by omega⟩)
    have h6 := (Real.sin_lt (show 0 < Real.pi * j / q by positivity)).le
    have h7 := one_div_le_one_div_of_le this h6
    refine le_trans (le_of_eq ?_) h7
    field_simp
  have h6 := log_add_one_le_harmonic m
  rw [harmonic_eq_sum_Icc] at h6
  push_cast at h6
  have h7 : Real.log n - Real.log 2 ≤ Real.log (m + 1) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [← Real.log_div hn0.ne' (by norm_num)]
    apply Real.log_le_log (by positivity)
    have : (n:ℝ) ≤ 2 * (m + 1) := by exact_mod_cast (by omega : n ≤ 2 * (m+1))
    linarith
  have h8 : 2 * ((q:ℝ) / Real.pi * ∑ j ∈ Finset.Icc 1 m, ((j:ℝ))⁻¹) ≤ ∑ j ∈ Finset.Ico 1 q, f j := by linarith
  have h9 : DD q = (∑ j ∈ Finset.Ico 1 q, f j) / 4 := rfl
  have h10 : 0 ≤ Real.log ((m:ℝ) + 1) := Real.log_nonneg (by have : (0:ℝ) ≤ m := by positivity
                                                             linarith)
  rw [h9]
  calc (n:ℝ) / (2 * Real.pi) * (Real.log n - Real.log 2) ≤ (n:ℝ) / (2 * Real.pi) * Real.log (m + 1) := by gcongr
    _ ≤ (q:ℝ) / (2 * Real.pi) * Real.log (m + 1) := by
        gcongr
        exact_mod_cast (by omega : n ≤ q)
    _ ≤ (q:ℝ) / (2 * Real.pi) * ∑ j ∈ Finset.Icc 1 m, ((j:ℝ))⁻¹ := by gcongr
    _ = 2 * ((q:ℝ) / Real.pi * ∑ j ∈ Finset.Icc 1 m, ((j:ℝ))⁻¹) / 4 := by field_simp; ring
    _ ≤ _ := by gcongr

lemma inv_sin_le (x : ℝ) (hx : 0 < x) (hx2 : x ≤ Real.pi / 2) : 1 / (2 * Real.sin x) ≤ 1 / (2 * x) + 1 := by
  have h1 := Real.sin_gt_sub_cube hx
  have h2 := Real.mul_le_sin hx.le hx2
  have h3 := Real.pi_lt_four
  have hπ := Real.pi_pos
  have h4 : x / 2 ≤ Real.sin x := by
    refine le_trans ?_ h2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hπ]
    nlinarith
  have hs : 0 < Real.sin x := by linarith
  have h5 : x - Real.sin x ≤ 2 * x * Real.sin x := by nlinarith [mul_pos hx hx, mul_pos hx hs]
  have : 1 / (2 * x) + 1 = (1 + 2 * x) / (2 * x) := by field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma r_upper (n h : ℕ) (hn : 1 ≤ n) (hh : 1 ≤ h) :
    ∑ k ∈ Finset.Icc 1 n, 1 / (2 * Real.sin (Real.pi * k / (n + h : ℕ))) ≤
      (n + h : ℝ) / (2 * Real.pi) * (1 + Real.log n + n / h) + n := by
  have hπ := Real.pi_pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hterm : ∀ k ∈ Finset.Icc 1 n, 1 / (2 * Real.sin (Real.pi * k / (n + h : ℕ))) ≤ (n + h : ℝ) / (2 * Real.pi) * (((k:ℝ))⁻¹ + 1 / h) + 1 := by
    intro k hk
    have hk := Finset.mem_Icc.1 hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk.1
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk.2
    push_cast
    have hA : 0 ≤ (n + h : ℝ) / (2 * Real.pi) * ((k:ℝ))⁻¹ := by positivity
    have hB : 0 ≤ (n + h : ℝ) / (2 * Real.pi) * (1 / h) := by positivity
    rw [mul_add]
    by_cases hx : Real.pi * k / (n + h) ≤ Real.pi / 2
    · have := inv_sin_le _ (by positivity) hx
      have e : 1 / (2 * (Real.pi * k / (n + h))) = (n + h : ℝ) / (2 * Real.pi) * ((k:ℝ))⁻¹ := by field_simp
      linarith
    · have e0 : Real.pi - Real.pi * k / (n + h) = Real.pi * (n + h - k) / (n + h) := by field_simp
      have hd : (0:ℝ) < n + h - k := by linarith
      have := inv_sin_le (Real.pi - Real.pi * k / (n + h)) (by rw [e0]; positivity) (by linarith)
      rw [Real.sin_pi_sub, e0] at this
      have e : 1 / (2 * (Real.pi * (n + h - k) / (n + h))) = (n + h : ℝ) / (2 * Real.pi) * (1 / (n + h - k)) := by field_simp
      have e2 : (n + h : ℝ) / (2 * Real.pi) * (1 / (n + h - k)) ≤ (n + h : ℝ) / (2 * Real.pi) * (1 / h) := by
        gcongr; linarith
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  have h6 := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h6
  push_cast at h6
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
  have : (n:ℝ) * (1 / h) = n / h := by ring
  rw [this]
  gcongr

lemma part2 : Tendsto (fun n : ℕ =>
      sInf {s : ℝ≥0∞ | ∃ z : ℕ → ℂ, IsUnitSequence z ∧
        s = ∑ k ∈ Finset.Icc 1 n, prefixLimsup z k} /
        ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi)))) := by
  have hπ := Real.pi_pos
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi1 : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlog
  have hi2 : Tendsto (fun n : ℕ => (√(Real.log n))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog)
  have hi3 : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => 1 / (2 * Real.pi) * (1 - Real.log 2 * (Real.log n)⁻¹)) atTop (𝓝 (1 / (2 * Real.pi))) := by
    have := (tendsto_const_nhds (x := 1 / (2 * Real.pi))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub (hi1.const_mul (Real.log 2)))
    simpa using this
  have hup : Tendsto (fun n : ℕ => 1 / (2 * Real.pi) * (1 + (√(Real.log n))⁻¹ + ((n:ℝ))⁻¹) * ((Real.log n)⁻¹ + 1 + (√(Real.log n))⁻¹) + (Real.log n)⁻¹) atTop (𝓝 (1 / (2 * Real.pi))) := by
    have := ((((hi2.const_add 1).add hi3).const_mul (1 / (2 * Real.pi))).mul ((hi1.add_const 1).add hi2)).add hi1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ENNReal.tendsto_ofReal hlo) (ENNReal.tendsto_ofReal hup) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 0] with n hn hL
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hN : 0 < (n:ℝ) * Real.log n := by positivity
    have e : 1 / (2 * Real.pi) * (1 - Real.log 2 * (Real.log n)⁻¹) = ((n:ℝ) / (2 * Real.pi) * (Real.log n - Real.log 2)) / (n * Real.log n) := by
      field_simp
    rw [e, ENNReal.ofReal_div_of_pos hN]
    refine ENNReal.div_le_div_right ?_ _
    refine (ENNReal.ofReal_le_ofReal (DD_lower n hn)).trans ?_
    refine le_sInf ?_
    rintro s ⟨z, hz, rfl⟩
    refine (lower_w (n+1) (by omega) z hz).trans ?_
    have : Finset.Ico 1 (n+1) = Finset.Icc 1 n := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [this]
    refine Finset.sum_le_sum fun k _ => ?_
    refine mul_le_of_le_one_left bot_le ?_
    rw [ENNReal.ofReal_le_one]
    have : 0 ≤ (k:ℝ) / (n+1:ℕ) := by positivity
    linarith
  · filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 0] with n hn hL
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hN : 0 < (n:ℝ) * Real.log n := by positivity
    set s := √(Real.log n) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hL
    have hLs : Real.log n = s^2 := (Real.sq_sqrt hL.le).symm
    set h := ⌈(n:ℝ) / s⌉₊ with hh
    have hh1 : 1 ≤ h := Nat.one_le_ceil_iff.2 (by positivity)
    have hh0 : (0:ℝ) < h := by exact_mod_cast hh1
    have hle1 : (h:ℝ) ≤ n / s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hle2 : (n:ℝ) / h ≤ s := by
      have := Nat.le_ceil ((n:ℝ) / s)
      rw [div_le_iff₀ hs0] at this
      rw [div_le_iff₀ hh0]; linarith
    have hU : ∑ k ∈ Finset.Icc 1 n, 1 / (2 * Real.sin (Real.pi * k / (n + h : ℕ))) ≤ (n + (n / s + 1) : ℝ) / (2 * Real.pi) * (1 + Real.log n + s) + n := by
      refine (r_upper n h hn hh1).trans ?_
      gcongr
    have e : 1 / (2 * Real.pi) * (1 + s⁻¹ + ((n:ℝ))⁻¹) * ((Real.log n)⁻¹ + 1 + s⁻¹) + (Real.log n)⁻¹ = ((n + (n / s + 1) : ℝ) / (2 * Real.pi) * (1 + Real.log n + s) + n) / (n * Real.log n) := by
      rw [hLs]; field_simp; try ring
    rw [e, ENNReal.ofReal_div_of_pos hN]
    refine ENNReal.div_le_div_right ?_ _
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hU)
    obtain ⟨z, hz, hz2⟩ := attain (n+h) (by omega)
    refine sInf_le ⟨z, hz, ?_⟩
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_Icc.1 hk
      exact (hz2 k (Finset.mem_Ico.2 ⟨hk.1, by omega⟩)).symm
    · intro k hk
      have hk := Finset.mem_Icc.1 hk
      have : 0 ≤ Real.sin (Real.pi * k / (n + h : ℕ)) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have h1 : (k:ℝ) ≤ (n + h : ℕ) := by exact_mod_cast (by omega : k ≤ n + h)
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 hπ.le
      positivity

end Prove2MeErdosPrefixPowers.Proof_sharp_limsup_extrema

open Prove2MeErdosPrefixPowers.Proof_sharp_limsup_extrema

theorem Prove2MeErdosPrefixPowers.sharp_limsup_extrema :
    (∀ q : ℕ, 2 ≤ q →
      IsLeast {s : ℝ≥0∞ | ∃ z : ℕ → ℂ, IsUnitSequence z ∧
        s = ∑ k ∈ Finset.Ico 1 q,
          ENNReal.ofReal (1 - (k : ℝ) / (q : ℝ)) * prefixLimsup z k}
        (ENNReal.ofReal ((∑ r ∈ Finset.Ico 1 q,
          1 / Real.sin (Real.pi * (r : ℝ) / (q : ℝ))) / 4))) ∧
    Tendsto (fun n : ℕ =>
      sInf {s : ℝ≥0∞ | ∃ z : ℕ → ℂ, IsUnitSequence z ∧
        s = ∑ k ∈ Finset.Icc 1 n, prefixLimsup z k} /
        ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (1 / (2 * Real.pi)))) := by
  refine ⟨fun q hq => ⟨?_, ?_⟩, part2⟩
  · obtain ⟨z, hz, h⟩ := attain q hq
    refine ⟨z, hz, ?_⟩
    change ENNReal.ofReal (DD q) = _
    rw [← sum_w q hq, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [h k hk, ENNReal.ofReal_mul]
      have := Finset.mem_Ico.1 hk
      have h2 : (k:ℝ) ≤ q := by exact_mod_cast this.2.le
      have : (k:ℝ)/q ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
      linarith
    · intro k hk
      have := Finset.mem_Ico.1 hk
      have h2 : (k:ℝ) ≤ q := by exact_mod_cast this.2.le
      have h3 : (k:ℝ)/q ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
      have : 0 ≤ Real.sin (Real.pi * k / q) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right Real.pi_pos.le h3
      exact mul_nonneg (by linarith) (by positivity)
  · rintro s ⟨z, hz, rfl⟩
    exact lower_w q hq z hz
