-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLebesgueLengths.Proof_sharp_asymptotic_length.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLebesgueLengths

open Filter Topology Prove2MeLebesgueLengths

namespace Prove2MeLebesgueLengths.Proof_sharp_asymptotic_length

lemma log_vert (b : ℝ) (hb : 0 ≤ b) :
    MeasureTheory.IntegrableOn (fun t:ℝ => Real.log (t^2+b^2) - Real.log (t^2+1)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0:ℝ), (Real.log (t^2+b^2) - Real.log (t^2+1)) = Real.pi*(b-1) := by
  set F : ℝ → ℝ := fun t => t*(Real.log (t^2+b^2) - Real.log (t^2+1)) + 2*b*Real.arctan (t/b) - 2*Real.arctan t with hF
  have hder : ∀ t ∈ Set.Ioi (0:ℝ), HasDerivAt F (Real.log (t^2+b^2) - Real.log (t^2+1)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have h1 : HasDerivAt (fun t:ℝ => t^2+b^2) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (b^2)
    have h2 : HasDerivAt (fun t:ℝ => t^2+1) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1:ℝ)
    have p1 : t^2+b^2 ≠ 0 := by positivity
    have p2 : t^2+1 ≠ 0 := by positivity
    have h3 := (hasDerivAt_id' t).mul ((h1.log p1).sub (h2.log p2))
    have h4 : HasDerivAt (fun t:ℝ => 2*b*Real.arctan (t/b)) (2*b^2/(t^2+b^2)) t := by
      rcases eq_or_lt_of_le hb with h | h
      · subst_vars; simpa using hasDerivAt_const t (0:ℝ)
      · have := (((hasDerivAt_id' t).div_const b).arctan).const_mul (2*b)
        refine this.congr_deriv ?_
        have e : 1+(t/b)^2 = (t^2+b^2)/b^2 := by field_simp; ring
        rw [e]
        field_simp
    have h5 := (Real.hasDerivAt_arctan t).const_mul 2
    refine ((h3.add h4).sub h5).congr_deriv ?_
    show 1*(Real.log (t^2+b^2)-Real.log (t^2+1)) + t*(2*t/(t^2+b^2) - 2*t/(t^2+1)) + 2*b^2/(t^2+b^2) - 2*(1/(1+t^2)) = _
    rw [show 1+t^2 = t^2+1 by ring]
    have e1 : t*(2*t/(t^2+b^2) - 2*t/(t^2+1)) + 2*b^2/(t^2+b^2) - 2*(1/(t^2+1)) = 0 := by
      field_simp; ring
    linarith
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    have h4 : Continuous (fun t:ℝ => 2*b*Real.arctan (t/b)) := by fun_prop
    have h6 : Continuous (fun t:ℝ => t * Real.log (t^2+1)) := by
      apply continuous_id.mul
      apply Continuous.log (by fun_prop)
      intro x; positivity
    have h7 : Continuous (fun t:ℝ => t * Real.log (t^2+b^2)) := by
      rcases eq_or_lt_of_le hb with h | h
      · have : (fun t:ℝ => t * Real.log (t^2+b^2)) = fun t => 2*(t*Real.log t) := by
          funext t; rw [← h]; simp [Real.log_pow]; ring
        rw [this]; exact continuous_const.mul Real.continuous_mul_log
      · apply continuous_id.mul
        apply Continuous.log (by fun_prop)
        intro x; positivity
    have : F = fun t => t * Real.log (t^2+b^2) - t * Real.log (t^2+1) + 2*b*Real.arctan (t/b) - 2*Real.arctan t := by
      funext t; simp only [hF]; ring
    rw [this]
    exact ((h7.sub h6).add h4).sub (by fun_prop)
  have hbd : ∀ t : ℝ, 0 < t → |Real.log (t^2+b^2) - Real.log (t^2+1)| ≤ |b^2-1|/t^2 := by
    intro t ht
    have p1 : 0 < t^2+b^2 := by positivity
    have p2 : 0 < t^2+1 := by positivity
    have key : ∀ A B : ℝ, 0 < A → 0 < B → t^2 ≤ B → Real.log A - Real.log B ≤ |A-B|/t^2 := by
      intro A B hA hB hB'
      rw [← Real.log_div hA.ne' hB.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hA hB)
      have e : A/B - 1 = (A-B)/B := by field_simp
      rw [e] at this
      refine this.trans ?_
      calc (A-B)/B ≤ |A-B|/B := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    rw [abs_le]
    constructor
    · have := key _ _ p2 p1 (by nlinarith [sq_nonneg b])
      have e : |t^2+1-(t^2+b^2)| = |b^2-1| := by rw [abs_sub_comm]; congr 1; ring
      rw [e] at this; linarith
    · have := key _ _ p1 p2 (by linarith)
      have e : |t^2+b^2-(t^2+1)| = |b^2-1| := by congr 1; ring
      rw [e] at this; linarith
  have hlim : Tendsto F atTop (𝓝 (Real.pi*(b-1))) := by
    have l1 : Tendsto (fun t:ℝ => t*(Real.log (t^2+b^2) - Real.log (t^2+1))) atTop (𝓝 0) := by
      have : Tendsto (fun t:ℝ => |b^2-1|/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ this
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
      calc _ ≤ t * (|b^2-1|/t^2) := by gcongr; exact hbd t ht
        _ = _ := by field_simp
    have l2 : Tendsto (fun t:ℝ => 2*Real.arctan t) atTop (𝓝 (2*(Real.pi/2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul 2
    have l3 : Tendsto (fun t:ℝ => 2*b*Real.arctan (t/b)) atTop (𝓝 (2*b*(Real.pi/2))) := by
      rcases eq_or_lt_of_le hb with h | h
      · rw [← h]; simp
      · exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp (tendsto_id.atTop_div_const h)).const_mul (2*b)
    convert (l1.add l3).sub l2 using 2
    ring
  have hF0 : F 0 = 0 := by simp [hF]
  rcases le_total 1 b with h | h
  · have hs : ∀ t ∈ Set.Ioi (0:ℝ), 0 ≤ Real.log (t^2+b^2) - Real.log (t^2+1) := by
      intro t ht
      have : Real.log (t^2+1) ≤ Real.log (t^2+b^2) := Real.log_le_log (by positivity) (by nlinarith)
      linarith
    refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hder hs hlim, ?_⟩
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hs hlim, hF0, sub_zero]
  · have hs : ∀ t ∈ Set.Ioi (0:ℝ), Real.log (t^2+b^2) - Real.log (t^2+1) ≤ 0 := by
      intro t ht
      have ht0 : (0:ℝ) < t := ht
      have : Real.log (t^2+b^2) ≤ Real.log (t^2+1) := Real.log_le_log (by positivity) (by nlinarith)
      linarith
    refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonpos hcont hder hs hlim, ?_⟩
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos hcont hder hs hlim, hF0, sub_zero]

lemma log_vert_full (b : ℝ) :
    MeasureTheory.Integrable (fun t:ℝ => Real.log (t^2+b^2) - Real.log (t^2+1)) ∧
    ∫ t : ℝ, (Real.log (t^2+b^2) - Real.log (t^2+1)) = 2*Real.pi*(|b|-1) := by
  obtain ⟨h1, h2⟩ := log_vert |b| (abs_nonneg b)
  simp only [sq_abs] at h1 h2
  constructor
  · rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
    refine MeasureTheory.IntegrableOn.union ?_ h1
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have := ((MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t:ℝ => Real.log (t^2+b^2) - Real.log (t^2+1)) (s := Set.Ioi 0)).2 h1
    have e : (Neg.neg ⁻¹' Set.Ioi (0:ℝ)) = Set.Iio 0 := by ext x; simp
    rw [e] at this
    refine this.congr_fun ?_ measurableSet_Iio
    intro t _; simp
  · have := integral_comp_abs (f := fun t:ℝ => Real.log (t^2+b^2) - Real.log (t^2+1))
    simp only [sq_abs] at this
    rw [this, h2]; ring

lemma log_horiz (a : ℝ) :
    MeasureTheory.Integrable (fun t:ℝ => Real.log ((t-a)^2+1) - Real.log (t^2+1) + 2*a*t/(t^2+1)) ∧
    ∫ t : ℝ, (Real.log ((t-a)^2+1) - Real.log (t^2+1) + 2*a*t/(t^2+1)) = 0 := by
  set h : ℝ → ℝ := fun t => Real.log ((t-a)^2+1) - Real.log (t^2+1) + 2*a*t/(t^2+1) with hh
  set C : ℝ := a^2*(8+2*a^2) + a^2 with hC
  have hbd : ∀ t, |h t| ≤ C/(t^2+1) := by
    intro t
    have p1 : 0 < (t-a)^2+1 := by positivity
    have p2 : 0 < t^2+1 := by positivity
    have u1 := Real.log_le_sub_one_of_pos (div_pos p1 p2)
    have u2 := Real.log_le_sub_one_of_pos (div_pos p2 p1)
    rw [Real.log_div p1.ne' p2.ne'] at u1
    rw [Real.log_div p2.ne' p1.ne'] at u2
    rw [abs_le]
    constructor
    · have k1 : h t ≥ 1 - (t^2+1)/((t-a)^2+1) + 2*a*t/(t^2+1) := by simp only [hh]; linarith
      refine le_trans ?_ k1
      have k2 : 1 - (t^2+1)/((t-a)^2+1) + 2*a*t/(t^2+1) = (a^2 - (a^2-2*a*t)^2/((t-a)^2+1))/(t^2+1) := by
        field_simp; ring
      rw [k2, ← neg_div]
      gcongr
      have k3 : (a^2-2*a*t)^2/((t-a)^2+1) ≤ a^2*(8+2*a^2) := by
        rw [div_le_iff₀ p1]
        have : (a-2*t)^2 ≤ (8+2*a^2)*((t-a)^2+1) := by nlinarith [sq_nonneg (2*(t-a)-a), sq_nonneg (a*(t-a)), sq_nonneg (t-a), sq_nonneg a]
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]
      nlinarith [sq_nonneg a]
    · have k1 : h t ≤ ((t-a)^2+1)/(t^2+1) - 1 + 2*a*t/(t^2+1) := by simp only [hh]; linarith
      refine k1.trans ?_
      have k2 : ((t-a)^2+1)/(t^2+1) - 1 + 2*a*t/(t^2+1) = a^2/(t^2+1) := by field_simp; ring
      rw [k2]; gcongr
      nlinarith [sq_nonneg a, sq_nonneg (a^2)]
  have hc : Continuous h := by
    have c1 : Continuous (fun t:ℝ => Real.log ((t-a)^2+1)) := Continuous.log (by fun_prop) (fun x => by positivity)
    have c2 : Continuous (fun t:ℝ => Real.log (t^2+1)) := Continuous.log (by fun_prop) (fun x => by positivity)
    have c3 : Continuous (fun t:ℝ => 2*a*t/(t^2+1)) := Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
    exact (c1.sub c2).add c3
  have hint : MeasureTheory.Integrable h := by
    have : MeasureTheory.Integrable (fun t:ℝ => C*(1+t^2)⁻¹) := integrable_inv_one_add_sq.const_mul C
    refine this.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]; refine (hbd t).trans (le_of_eq ?_)
    rw [div_eq_mul_inv, add_comm]
  refine ⟨hint, ?_⟩
  set F : ℝ → ℝ := fun t => (t-a)*h t - (t-a)*(2*a*t)/(t^2+1) + 2*a + 2*Real.arctan (t-a) - 2*Real.arctan t with hF
  have hF' : F = fun t => (t-a)*Real.log ((t-a)^2+1) - (t-a)*Real.log (t^2+1) + 2*a + 2*Real.arctan (t-a) - 2*Real.arctan t := by
    funext t; simp only [hF, hh]; ring
  have hder : ∀ t, HasDerivAt F (h t) t := by
    intro t
    rw [hF']
    have h1 : HasDerivAt (fun t:ℝ => (t-a)^2+1) (2*(t-a)) t := by
      simpa using (((hasDerivAt_id t).sub_const a).pow 2).add_const (1:ℝ)
    have h2 : HasDerivAt (fun t:ℝ => t^2+1) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1:ℝ)
    have p1 : (t-a)^2+1 ≠ 0 := by positivity
    have p2 : t^2+1 ≠ 0 := by positivity
    have p3 : 1+(t-a)^2 ≠ 0 := by positivity
    have p4 : 1+t^2 ≠ 0 := by positivity
    have h0 : HasDerivAt (fun t:ℝ => t-a) 1 t := (hasDerivAt_id t).sub_const a
    have := (((((h0.mul (h1.log p1)).sub (h0.mul (h2.log p2))).add_const (2*a)).add (h0.arctan.const_mul 2)).sub ((Real.hasDerivAt_arctan t).const_mul 2))
    refine this.congr_deriv ?_
    show _ = Real.log ((t-a)^2+1) - Real.log (t^2+1) + 2*a*t/(t^2+1)
    rw [show 1+t^2 = t^2+1 by ring, show 1+(t-a)^2 = (t-a)^2+1 by ring]
    have e1 : (t-a)*(2*(t-a)/((t-a)^2+1)) + 2*(1/((t-a)^2+1)*1) = 2 := by
      field_simp
    have e2 : 2*a*t/(t^2+1) + (t-a)*(2*t/(t^2+1)) + 2*(1/(t^2+1)) = 2 := by
      field_simp; ring
    linarith
  have lim1 : ∀ l : Filter ℝ, Tendsto (fun t:ℝ => |t|) l atTop → Tendsto (fun t => (t-a)*h t - (t-a)*(2*a*t)/(t^2+1) + 2*a) l (𝓝 0) := by
    intro l hl
    have : Tendsto (fun t:ℝ => (C*(1+|a|) + 2 * |a| * (1+|a|))/|t|) l (𝓝 0) := tendsto_const_nhds.div_atTop hl
    refine squeeze_zero_norm' ?_ this
    filter_upwards [hl.eventually_ge_atTop 1] with t ht
    have p2 : 0 < t^2+1 := by positivity
    have ht0 : 0 < |t| := by linarith
    have e : (t-a)*h t - (t-a)*(2*a*t)/(t^2+1) + 2*a = (t-a)*h t + (2*a+2*a^2*t)/(t^2+1) := by
      field_simp; ring
    rw [e, Real.norm_eq_abs]
    have hC0 : 0 ≤ C := by positivity
    have b1 : |t-a| ≤ |t| * (1+|a|) := by
      have := abs_sub t a
      nlinarith [abs_nonneg a]
    have b2 : |2*a+2*a^2*t| ≤ 2 * |a| * (1+|a|) * |t| := by
      calc _ ≤ |2*a|+|2*a^2*t| := abs_add_le _ _
        _ = 2 * |a| +2 * |a|^2 * |t| := by simp [abs_mul]
        _ ≤ _ := by nlinarith [abs_nonneg a]
    have b3 : |t|/(t^2+1) ≤ 1/|t| := by
      rw [div_le_div_iff₀ p2 ht0, ← sq_abs t]; nlinarith
    calc _ ≤ |(t-a)*h t| + |(2*a+2*a^2*t)/(t^2+1)| := abs_add_le _ _
      _ = |t-a| * |h t| + |2*a+2*a^2*t|/(t^2+1) := by rw [abs_mul, abs_div, abs_of_pos p2]
      _ ≤ (|t| * (1+|a|))*(C/(t^2+1)) + (2 * |a| * (1+|a|) * |t|)/(t^2+1) := by
          gcongr
          exact hbd t
      _ = (C*(1+|a|)+2 * |a| * (1+|a|))*(|t|/(t^2+1)) := by ring
      _ ≤ (C*(1+|a|)+2 * |a| * (1+|a|))*(1/|t|) := by gcongr
      _ = _ := by ring
  have atTop' := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have atBot' := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  have T1 : Tendsto F atTop (𝓝 0) := by
    have := ((lim1 atTop tendsto_abs_atTop_atTop).add ((atTop'.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)).const_mul 2)).sub (atTop'.const_mul 2)
    simpa [hF, Function.comp_def, sub_eq_add_neg] using this
  have T2 : Tendsto F atBot (𝓝 0) := by
    have := ((lim1 atBot tendsto_abs_atBot_atTop).add ((atBot'.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id)).const_mul 2)).sub (atBot'.const_mul 2)
    simpa [hF, Function.comp_def, sub_eq_add_neg] using this
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hder hint T2 T1]; simp

noncomputable def psi (z : ℂ) (t : ℝ) : ℝ := 2*Real.log ‖(t:ℂ)-z‖ - Real.log (t^2+1) + 2*z.re*t/(t^2+1)

lemma psi_int (z : ℂ) : MeasureTheory.Integrable (psi z) ∧ ∫ t, psi z t = 2*Real.pi*(|z.im|-1) := by
  obtain ⟨h1,h2⟩ := log_vert_full z.im
  obtain ⟨h3,h4⟩ := log_horiz z.re
  have e : psi z = fun t => (Real.log ((t-z.re)^2+z.im^2) - Real.log ((t-z.re)^2+1)) + (Real.log ((t-z.re)^2+1) - Real.log (t^2+1) + 2*z.re*t/(t^2+1)) := by
    funext t
    have : 2*Real.log ‖(t:ℂ)-z‖ = Real.log ((t-z.re)^2+z.im^2) := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ← Real.log_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1; simp; ring
    simp only [psi, this]; ring
  have h1' := h1.comp_sub_right z.re
  rw [e]
  refine ⟨h1'.add h3, ?_⟩
  rw [MeasureTheory.integral_add h1' h3, h4, add_zero, MeasureTheory.integral_sub_right_eq_self (fun t:ℝ => Real.log (t^2+z.im^2) - Real.log (t^2+1)) z.re, h2]

lemma psi_msum (Z : Multiset ℂ) : MeasureTheory.Integrable (fun t => (Z.map (fun z => psi z t)).sum) ∧
    ∫ t, (Z.map (fun z => psi z t)).sum = (Z.map (fun z => 2*Real.pi*(|z.im|-1))).sum := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨(psi_int z).1.add ih.1, by rw [MeasureTheory.integral_add (psi_int z).1 ih.1, ih.2, (psi_int z).2]⟩

lemma psi_msum_eq (Z : Multiset ℂ) (t : ℝ) : (Z.map (fun z => psi z t)).sum =
    2*(Z.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum - Z.card*Real.log (t^2+1) + 2*(Z.sum).re*t/(t^2+1) := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons, Complex.add_re]
    simp only [psi]
    push_cast; ring

lemma two_msum (Z W : Multiset ℂ) (hc : Z.card = W.card) (hs : Z.sum.re = W.sum.re) :
    MeasureTheory.Integrable (fun t:ℝ => (Z.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum - (W.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum) ∧
    ∫ t:ℝ, ((Z.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum - (W.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum) =
      Real.pi*((Z.map (fun z => |z.im|)).sum - (W.map (fun z => |z.im|)).sum) := by
  have e : (fun t:ℝ => (Z.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum - (W.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum) =
     fun t => (1/2:ℝ)*((Z.map (fun z => psi z t)).sum - (W.map (fun z => psi z t)).sum) := by
    funext t; rw [psi_msum_eq, psi_msum_eq, hc, hs]; ring
  have k : ∀ Z : Multiset ℂ, (Z.map (fun z => 2*Real.pi*(|z.im|-1))).sum = 2*Real.pi*(Z.map (fun z => |z.im|)).sum - 2*Real.pi*Z.card := by
    intro Z
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons z Z ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons]; push_cast; ring
  rw [e]
  have h1 := psi_msum Z
  have h2 := psi_msum W
  refine ⟨(h1.1.sub h2.1).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub h1.1 h2.1, h1.2, h2.2, k, k, hc]; ring

/-- the U function -/
noncomputable def UU (w : ℂ) : ℝ := Real.sqrt ((‖1-w^2‖ + 1 - (w^2).re)/2)

lemma UU_le (w : ℂ) : UU w ≤ 1 + |w.im| := by
  unfold UU
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : ‖1-w^2‖ ≤ 1 + (w.re^2+w.im^2) := by
    calc _ ≤ ‖(1:ℂ)‖+‖w^2‖ := norm_sub_le _ _
      _ = _ := by rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 : (w^2).re = w.re^2-w.im^2 := by simp [pow_two]
  rw [h2]
  nlinarith [abs_nonneg w.im, sq_abs w.im]

lemma UU_real (r : ℝ) (hr : 1 ≤ |r|) : UU (r:ℂ) = 0 := by
  unfold UU
  have h : 1 ≤ r^2 := by rw [← sq_abs]; nlinarith
  have : ‖1-(r:ℂ)^2‖ = r^2-1 := by
    rw [show 1-(r:ℂ)^2 = ((1-r^2:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  rw [this, show ((r:ℂ)^2).re = r^2 by rw [← Complex.ofReal_pow, Complex.ofReal_re]]
  simp

lemma UU_cont : Continuous UU := by
  unfold UU
  apply Real.continuous_sqrt.comp
  have : Continuous (fun w:ℂ => (w^2).re) := Complex.continuous_re.comp (by fun_prop)
  exact ((by fun_prop : Continuous fun w:ℂ => ‖1-w^2‖ + 1).sub this).div_const 2

lemma UU_int (w : ℂ) : MeasureTheory.Integrable (fun t:ℝ => Real.log ‖1-w^2/(1+(t:ℂ)^2)‖) ∧
    ∫ t:ℝ, Real.log ‖1-w^2/(1+(t:ℂ)^2)‖ = 2*Real.pi*(UU w - 1) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1-w^2) (n := 2) (by norm_num)
  have hU : UU w = |c.re| := by
    unfold UU
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    have h1 : ‖1-w^2‖ = c.re^2+c.im^2 := by
      rw [← hc, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : (w^2).re = 1-(c.re^2-c.im^2) := by
      have : w^2 = 1-c^2 := by rw [hc]; ring
      rw [this]; simp [pow_two]
    rw [h1, h2]; ring
  obtain ⟨h1, h2⟩ := two_msum {Complex.I*c, -(Complex.I*c)} {Complex.I, -Complex.I} (by simp) (by simp)
  have e : (fun t:ℝ => (({Complex.I*c, -(Complex.I*c)} : Multiset ℂ).map (fun z => Real.log ‖(t:ℂ)-z‖)).sum - (({Complex.I, -Complex.I} : Multiset ℂ).map (fun z => Real.log ‖(t:ℂ)-z‖)).sum) =ᵐ[MeasureTheory.volume] fun t:ℝ => Real.log ‖1-w^2/(1+(t:ℂ)^2)‖ := by
    have hf : ∀ᵐ t:ℝ, t ∉ ({(Complex.I*c).re, (-(Complex.I*c)).re} : Set ℝ) :=
      (Set.Finite.measure_zero (by simp) MeasureTheory.volume : MeasureTheory.volume ({(Complex.I*c).re, (-(Complex.I*c)).re} : Set ℝ) = 0) |> fun h => MeasureTheory.measure_eq_zero_iff_ae_notMem.1 h
    filter_upwards [hf] with t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    have n1 : (t:ℂ) - Complex.I*c ≠ 0 := fun h => ht.1 (by have := congrArg Complex.re h; simp at this ⊢; linarith)
    have n2 : (t:ℂ) - -(Complex.I*c) ≠ 0 := fun h => ht.2 (by have := congrArg Complex.re h; simp at this ⊢; linarith)
    have n3 : (t:ℂ) - Complex.I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
    have n4 : (t:ℂ) - -Complex.I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    rw [← Real.log_mul (norm_ne_zero_iff.2 n1) (norm_ne_zero_iff.2 n2), ← Real.log_mul (norm_ne_zero_iff.2 n3) (norm_ne_zero_iff.2 n4),
      ← norm_mul, ← norm_mul, ← Real.log_div (norm_ne_zero_iff.2 (mul_ne_zero n1 n2)) (norm_ne_zero_iff.2 (mul_ne_zero n3 n4)), ← norm_div]
    congr 2
    have e1 : ((t:ℂ) - Complex.I)*(t - -Complex.I) = 1+(t:ℂ)^2 := by ring_nf; simp; ring
    have e2 : ((t:ℂ) - Complex.I*c)*(t - -(Complex.I*c)) = 1+(t:ℂ)^2-w^2 := by
      have : ((t:ℂ) - Complex.I*c)*(t - -(Complex.I*c)) = t^2 - Complex.I^2*c^2 := by ring
      rw [this, hc, Complex.I_sq]; ring
    have n5 := mul_ne_zero n3 n4
    rw [e1] at n5
    rw [e1, e2, sub_div, div_self n5]
  refine ⟨h1.congr e, ?_⟩
  rw [← MeasureTheory.integral_congr_ae e, h2, hU]
  simp; ring

noncomputable def GG {N:ℕ} (a x : Fin N → ℝ) (ε : ℝ) (y : ℝ) : ℂ := ∑ j, (a j:ℂ)/((y:ℂ) - ((x j:ℂ) - ε*Complex.I))

lemma log_eval_roots (P : Polynomial ℂ) (hP : P.Monic) (y : ℂ) (hy : P.eval y ≠ 0) :
    Real.log ‖P.eval y‖ = (P.roots.map (fun z => Real.log ‖y - z‖)).sum := by
  have hs := IsAlgClosed.splits P
  have h1 : P.eval y = (P.roots.map (fun z => y - z)).prod := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hP]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]; simp
  have hne : ∀ z ∈ P.roots, y - z ≠ 0 := by
    intro z hz h
    have : y = z := by linear_combination h
    subst this
    exact hy (Polynomial.isRoot_of_mem_roots hz)
  rw [h1]
  generalize P.roots = Z at hne
  induction Z using Multiset.induction_on with
  | empty => simp
  | cons z Z ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have h2 : (Z.map (fun z => y - z)).prod ≠ 0 := by
      intro h0
      obtain ⟨z', hz', h00⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h0)
      exact hne z' (Multiset.mem_cons_of_mem hz') h00
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hne z (Multiset.mem_cons_self _ _))) (norm_ne_zero_iff.2 h2), ih]
    intro z' hz'; exact hne z' (Multiset.mem_cons_of_mem hz')

lemma GG_log_int {N:ℕ} (a x : Fin N → ℝ) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T) :
    MeasureTheory.Integrable (fun y:ℝ => Real.log ‖1 - (GG a x ε y)^2/(T:ℂ)^2‖) ∧
    0 ≤ ∫ y:ℝ, Real.log ‖1 - (GG a x ε y)^2/(T:ℂ)^2‖ := by
  classical
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp [GG]
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set p : Fin N → ℂ := fun j => (x j:ℂ) - ε*Complex.I with hp
  have hpim : ∀ j, (p j).im = -ε := by intro j; simp [hp]
  set P : Polynomial ℂ := ∏ j, (Polynomial.X - Polynomial.C (p j)) with hPdef
  set A : Polynomial ℂ := ∑ j, Polynomial.C ((a j:ℂ)/T) * ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (p i)) with hAdef
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hPd : P.natDegree = N := by
    rw [hPdef, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]; simp
  have hAd : A.natDegree ≤ N-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]; simp
  have hP2m : (P^2).Monic := hPm.pow 2
  have hP2d : (P^2).natDegree = 2*N := by rw [hPm.natDegree_pow, hPd]
  have hA2d : (A^2).natDegree ≤ 2*(N-1) := Polynomial.natDegree_pow_le.trans (by gcongr)
  have hdl : (A^2).degree < (P^2).degree := by
    apply Polynomial.degree_lt_degree; omega
  set Q : Polynomial ℂ := P^2 - A^2 with hQ
  have hQm : Q.Monic := hP2m.sub_of_left hdl
  have hQd : Q.natDegree = 2*N := by
    rw [hQ, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hP2d]
  have hcard : Q.roots.card = (P^2).roots.card := by
    rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots, ← (IsAlgClosed.splits (P^2)).natDegree_eq_card_roots, hQd, hP2d]
  have hsum : Q.roots.sum = (P^2).roots.sum := by
    have h1 := (IsAlgClosed.splits Q).nextCoeff_eq_neg_sum_roots_of_monic hQm
    have h2 := (IsAlgClosed.splits (P^2)).nextCoeff_eq_neg_sum_roots_of_monic hP2m
    have h3 : Q.nextCoeff = (P^2).nextCoeff := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), Polynomial.nextCoeff_of_natDegree_pos (by omega), hQd, hP2d, hQ, Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := A^2) (by omega), sub_zero]
    rw [h1, h2] at h3
    exact neg_injective h3
  obtain ⟨i1, i2⟩ := two_msum Q.roots (P^2).roots hcard (by rw [hsum])
  have hPe : ∀ y:ℝ, P.eval (y:ℂ) ≠ 0 := by
    intro y
    rw [hPdef, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j _ h
    have := congrArg Complex.im h
    simp [hpim] at this
    exact hε.ne' this
  have hAe : ∀ y:ℝ, A.eval (y:ℂ) = P.eval (y:ℂ) * (GG a x ε y / T) := by
    intro y
    rw [hAdef, Polynomial.eval_finsetSum, GG, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : P.eval (y:ℂ) = ((y:ℂ) - p j) * ∏ i ∈ Finset.univ.erase j, ((y:ℂ) - p i) := by
      rw [hPdef, Polynomial.eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; simp
    have h2 : (y:ℂ) - p j ≠ 0 := by
      intro h; have := hPe y; rw [h1, h, zero_mul] at this; exact this rfl
    rw [h1, Polynomial.eval_mul, Polynomial.eval_prod]
    simp only [Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    show _ = _ * (_/((y:ℂ) - p j)/T)
    field_simp
  have e : (fun t:ℝ => (Q.roots.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum - ((P^2).roots.map (fun z => Real.log ‖(t:ℂ)-z‖)).sum) =ᵐ[MeasureTheory.volume] fun y:ℝ => Real.log ‖1 - (GG a x ε y)^2/(T:ℂ)^2‖ := by
    have hf : ∀ᵐ y:ℝ, y ∉ ((fun y:ℝ => (y:ℂ)) ⁻¹' (Q.roots.toFinset : Set ℂ)) := by
      apply MeasureTheory.measure_eq_zero_iff_ae_notMem.1
      apply Set.Finite.measure_zero
      exact (Finset.finite_toSet _).preimage (Complex.ofReal_injective.injOn)
    filter_upwards [hf] with y hy
    have hQe : Q.eval (y:ℂ) ≠ 0 := by
      intro h; apply hy
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hQm.ne_zero).2 h
    have hP2e : (P^2).eval (y:ℂ) ≠ 0 := by rw [Polynomial.eval_pow]; exact pow_ne_zero 2 (hPe y)
    rw [← log_eval_roots Q hQm _ hQe, ← log_eval_roots _ hP2m _ hP2e, ← Real.log_div (norm_ne_zero_iff.2 hQe) (norm_ne_zero_iff.2 hP2e), ← norm_div]
    congr 2
    rw [hQ, Polynomial.eval_sub, sub_div, div_self hP2e, Polynomial.eval_pow, Polynomial.eval_pow, hAe]
    have := hPe y
    field_simp
  refine ⟨i1.congr e, ?_⟩
  rw [← MeasureTheory.integral_congr_ae e, i2]
  apply mul_nonneg Real.pi_pos.le
  have hW : ((P^2).roots.map (fun z => |z.im|)).sum = |((P^2).roots.sum).im| := by
    have hall : ∀ z ∈ (P^2).roots, z.im = -ε := by
      intro z hz
      have h1 := Polynomial.isRoot_of_mem_roots hz
      rw [Polynomial.IsRoot, Polynomial.eval_pow] at h1
      have h2 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
      rw [hPdef, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h2
      obtain ⟨j, _, hj⟩ := h2
      have : z = p j := by simp at hj; linear_combination hj
      rw [this, hpim]
    generalize (P^2).roots = W at hall
    have : (W.map (fun z => |z.im|)).sum = W.card*ε ∧ W.sum.im = -(W.card*ε) := by
      induction W using Multiset.induction_on with
      | empty => simp
      | cons z Z ih =>
        have := ih (fun z' hz' => hall z' (Multiset.mem_cons_of_mem hz'))
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im, this.1, this.2, hall z (Multiset.mem_cons_self _ _), Multiset.card_cons, abs_neg, abs_of_pos hε]
        push_cast; constructor <;> ring
    rw [this.1, this.2, abs_neg, abs_of_nonneg (by positivity)]
  have hZ : ∀ Z : Multiset ℂ, |(Z.sum).im| ≤ (Z.map (fun z => |z.im|)).sum := by
    intro Z
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons z Z ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
      exact (abs_add_le _ _).trans (by linarith)
  rw [hW, ← hsum]
  linarith [hZ Q.roots]

noncomputable def pp {N:ℕ} (a x : Fin N → ℝ) (ε : ℝ) (y : ℝ) : ℝ := ∑ j, |a j| * (ε/((y-x j)^2+ε^2))

open MeasureTheory in
lemma pois_int (ε c : ℝ) (hε : 0 < ε) : Integrable (fun y:ℝ => ε/((y-c)^2+ε^2)) ∧ ∫ y:ℝ, ε/((y-c)^2+ε^2) = Real.pi := by
  have e : (fun y:ℝ => ε/((y-c)^2+ε^2)) = fun y => (fun u:ℝ => ε⁻¹*(1+(u/ε)^2)⁻¹) (y-c) := by
    funext y; field_simp; ring
  have i1 : Integrable (fun u:ℝ => ε⁻¹*(1+(u/ε)^2)⁻¹) := (integrable_inv_one_add_sq.comp_div hε.ne').const_mul _
  rw [e]
  refine ⟨i1.comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun u:ℝ => ε⁻¹*(1+(u/ε)^2)⁻¹) c, integral_const_mul,
    Measure.integral_comp_div (fun u:ℝ => (1+u^2)⁻¹) ε, integral_univ_inv_one_add_sq, abs_of_pos hε, smul_eq_mul]
  field_simp

open MeasureTheory in
lemma pp_int {N:ℕ} (a x : Fin N → ℝ) (ε : ℝ) (hε : 0 < ε) : Integrable (pp a x ε) ∧ ∫ y, pp a x ε y = Real.pi*∑ j, |a j| := by
  constructor
  · exact integrable_finsetSum _ (fun j _ => (pois_int ε (x j) hε).1.const_mul _)
  · unfold pp
    rw [integral_finsetSum _ (fun j _ => (pois_int ε (x j) hε).1.const_mul _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, (pois_int ε (x j) hε).2]; ring

lemma term_normSq (y c ε : ℝ) : ‖(y:ℂ) - ((c:ℂ) - ε*Complex.I)‖^2 = (y-c)^2+ε^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

lemma GG_im_le {N:ℕ} (a x : Fin N → ℝ) (ε y : ℝ) (hε : 0 < ε) : |(GG a x ε y).im| ≤ pp a x ε y := by
  unfold GG pp
  rw [Complex.im_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
  rw [Complex.div_im, Complex.normSq_eq_norm_sq, term_normSq]
  simp
  rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos (by positivity : 0 < (y-x j)^2+ε^2)]; ring

lemma GG_cont {N:ℕ} (a x : Fin N → ℝ) (ε : ℝ) (hε : 0 < ε) : Continuous (GG a x ε) := by
  unfold GG
  refine continuous_finsetSum _ (fun j _ => Continuous.div (by fun_prop) (by fun_prop) ?_)
  intro y h
  have := term_normSq y (x j) ε
  rw [h] at this; simp at this; nlinarith [sq_nonneg (y-x j), sq_pos_of_pos hε]

open MeasureTheory in
lemma GG_sq_int {N:ℕ} (a x : Fin N → ℝ) (ε : ℝ) (hε : 0 < ε) : Integrable (fun y => ‖GG a x ε y‖^2) := by
  have h1 : ∀ y, ‖GG a x ε y‖^2 ≤ N * ∑ j, (a j)^2/ε*(ε/((y-x j)^2+ε^2)) := by
    intro y
    have h2 : ‖GG a x ε y‖^2 ≤ (∑ j, ‖(a j:ℂ)/((y:ℂ) - ((x j:ℂ) - ε*Complex.I))‖)^2 := by
      gcongr; exact norm_sum_le _ _
    refine h2.trans ?_
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    gcongr with j _
    rw [norm_div, div_pow, term_normSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    apply le_of_eq; field_simp
  have h3 : Integrable (fun y => (N:ℝ) * ∑ j, (a j)^2/ε*(ε/((y-x j)^2+ε^2))) :=
    (integrable_finsetSum _ (fun j _ => (pois_int ε (x j) hε).1.const_mul _)).const_mul _
  refine h3.mono' ((GG_cont a x ε hε).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact h1 y

open MeasureTheory in
lemma UU_GG_int {N:ℕ} (a x : Fin N → ℝ) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun y => UU (GG a x ε y) - 1) ∧ 0 ≤ ∫ y, (UU (GG a x ε y) - 1) := by
  set f : ℝ × ℝ → ℝ := fun q => Real.log ‖1-(GG a x ε q.2)^2/(1+(q.1:ℂ)^2)‖ with hf
  have hT : ∀ t:ℝ, Integrable (fun y => f (t,y)) ∧ 0 ≤ ∫ y, f (t,y) := by
    intro t
    have := GG_log_int a x ε (Real.sqrt (1+t^2)) hε (by positivity)
    have e : ((Real.sqrt (1+t^2) : ℝ):ℂ)^2 = 1+(t:ℂ)^2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    rw [e] at this
    exact this
  have hne : ∀ t:ℝ, (1+(t:ℂ)^2) ≠ 0 := by
    intro t; rw [show (1+(t:ℂ)^2) = ((1+t^2:ℝ):ℂ) by push_cast; ring]
    exact_mod_cast (by positivity : (1+t^2:ℝ) ≠ 0)
  have hmeas : Measurable f := by
    apply Real.measurable_log.comp
    apply Continuous.measurable
    have g1 : Continuous (fun q:ℝ×ℝ => GG a x ε q.2) := (GG_cont a x ε hε).comp continuous_snd
    exact (continuous_const.sub ((g1.pow 2).div (by fun_prop) (fun q => hne q.1))).norm
  set S := ∫ y, ‖GG a x ε y‖^2 with hS
  have hup : ∀ t y, f (t,y) ≤ ‖GG a x ε y‖^2*(1+t^2)⁻¹ := by
    intro t y
    have nn : ‖(GG a x ε y)^2/(1+(t:ℂ)^2)‖ = ‖GG a x ε y‖^2*(1+t^2)⁻¹ := by
      rw [norm_div, norm_pow, show (1+(t:ℂ)^2) = ((1+t^2:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; rfl
    rcases eq_or_ne (‖1-(GG a x ε y)^2/(1+(t:ℂ)^2)‖) 0 with h | h
    · simp only [hf, h, Real.log_zero]; positivity
    · have h1 := Real.log_le_sub_one_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
      have h2 : ‖1-(GG a x ε y)^2/(1+(t:ℂ)^2)‖ ≤ 1 + ‖(GG a x ε y)^2/(1+(t:ℂ)^2)‖ :=
        (norm_sub_le _ _).trans (by rw [norm_one])
      rw [nn] at h2
      simp only [hf]; linarith
  have hint : Integrable f (volume.prod volume) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => (hT t).1, ?_⟩
    have hd : Integrable (fun t:ℝ => (2*S)*(1+t^2)⁻¹) := integrable_inv_one_add_sq.const_mul _
    refine hd.mono' (hmeas.aestronglyMeasurable.norm.integral_prod_right') (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have i2 : Integrable (fun y => 2*(‖GG a x ε y‖^2*(1+t^2)⁻¹) - f (t,y)) :=
      (((GG_sq_int a x ε hε).mul_const _).const_mul 2).sub (hT t).1
    calc ∫ y, ‖f (t,y)‖ ≤ ∫ y, (2*(‖GG a x ε y‖^2*(1+t^2)⁻¹) - f (t,y)) := by
          apply integral_mono (hT t).1.norm i2
          intro y
          have h1 := hup t y
          have h2 : 0 ≤ ‖GG a x ε y‖^2*(1+t^2)⁻¹ := by positivity
          show |f (t,y)| ≤ _
          rw [abs_le]; constructor <;> simp only <;> linarith
      _ = (2*S)*(1+t^2)⁻¹ - ∫ y, f (t,y) := by
          rw [integral_sub (((GG_sq_int a x ε hε).mul_const _).const_mul 2) (hT t).1, integral_const_mul, integral_mul_const]; ring
      _ ≤ _ := by linarith [(hT t).2]
  have h1 : (fun y => ∫ t, f (t,y)) = fun y => 2*Real.pi*(UU (GG a x ε y) - 1) := by
    funext y; exact (UU_int (GG a x ε y)).2
  have h2 := hint.integral_prod_right
  rw [h1] at h2
  have hpi := Real.pi_pos
  have h3 : ∫ y, 2*Real.pi*(UU (GG a x ε y) - 1) = ∫ t, ∫ y, f (t,y) := by
    rw [← h1, ← integral_prod_symm f hint, integral_prod f hint]
  constructor
  · have := h2.const_mul (2*Real.pi)⁻¹
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only; field_simp
  · rw [integral_const_mul] at h3
    have h4 : 0 ≤ ∫ t, ∫ y, f (t,y) := integral_nonneg fun t => (hT t).2
    rw [← h3] at h4
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h4

open MeasureTheory in
lemma weak_one {N:ℕ} (a x : Fin N → ℝ) :
    volume {y:ℝ | (∀ j, y ≠ x j) ∧ 1 ≤ |∑ j, a j/(y - x j)|} ≤ ENNReal.ofReal (Real.pi*∑ j, |a j|) := by
  set e : ℕ → ℝ := fun n => 1/((n:ℝ)+1) with he
  have hep : ∀ n, 0 < e n := fun n => by simp only [he]; positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → ℝ → ℝ := fun n y => pp a x (e n) y - (UU (GG a x (e n) y) - 1) with hF
  have hFi : ∀ n, Integrable (F n) := fun n => (pp_int a x _ (hep n)).1.sub (UU_GG_int a x _ (hep n)).1
  have hF0 : ∀ n y, 0 ≤ F n y := by
    intro n y
    have h1 := UU_le (GG a x (e n) y)
    have h2 := GG_im_le a x (e n) y (hep n)
    simp only [hF]; linarith
  have hFb : ∀ n, ∫⁻ y, ENNReal.ofReal (F n y) ≤ ENNReal.ofReal (Real.pi*∑ j, |a j|) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (Eventually.of_forall (hF0 n))]
    apply ENNReal.ofReal_le_ofReal
    simp only [hF]
    rw [integral_sub (pp_int a x _ (hep n)).1 (UU_GG_int a x _ (hep n)).1, (pp_int a x _ (hep n)).2]
    linarith [(UU_GG_int a x _ (hep n)).2]
  have hFm : ∀ n, Measurable fun y => ENNReal.ofReal (F n y) := by
    intro n
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.sub
    · unfold pp; fun_prop
    · exact ((UU_cont.comp (GG_cont a x _ (hep n))).measurable).sub_const 1
  set E := {y:ℝ | (∀ j, y ≠ x j) ∧ 1 ≤ |∑ j, a j/(y - x j)|} with hE
  have hlim : ∀ y ∈ E, Tendsto (fun n => ENNReal.ofReal (F n y)) atTop (𝓝 1) := by
    rintro y ⟨hy1, hy2⟩
    rw [← ENNReal.ofReal_one]
    apply ENNReal.tendsto_ofReal
    have t1 : Tendsto (fun n => pp a x (e n) y) atTop (𝓝 0) := by
      have : Tendsto (fun n => pp a x (e n) y) atTop (𝓝 (∑ j, |a j| * (0/((y-x j)^2+0^2)))) := by
        unfold pp
        refine tendsto_finsetSum _ (fun j _ => ?_)
        refine (Tendsto.div het ((het.pow 2).const_add _) ?_).const_mul _
        have := sub_ne_zero.2 (hy1 j); positivity
      simpa using this
    have t2 : Tendsto (fun n => GG a x (e n) y) atTop (𝓝 ((∑ j, a j/(y - x j) : ℝ):ℂ)) := by
      have : Tendsto (fun n => GG a x (e n) y) atTop (𝓝 (∑ j, (a j:ℂ)/((y:ℂ) - ((x j:ℂ) - ((0:ℝ):ℂ)*Complex.I)))) := by
        unfold GG
        refine tendsto_finsetSum _ (fun j _ => ?_)
        refine Tendsto.div tendsto_const_nhds ?_ ?_
        · exact (((Complex.continuous_ofReal.tendsto 0).comp het).mul_const _).const_sub _ |>.const_sub _
        · simp only [Complex.ofReal_zero, zero_mul, sub_zero]
          exact_mod_cast sub_ne_zero.2 (hy1 j)
      convert this using 2
      push_cast; simp
    have t3 := (UU_cont.tendsto _).comp t2
    rw [UU_real _ hy2] at t3
    have := t1.sub (t3.sub_const 1)
    simpa [hF] using this
  have hEm : MeasurableSet E := by
    apply MeasurableSet.inter
    · have : {y:ℝ | ∀ j, y ≠ x j} = ⋂ j, {x j}ᶜ := by ext; simp
      show MeasurableSet {y:ℝ | ∀ j, y ≠ x j}
      rw [this]
      exact MeasurableSet.iInter fun j => (measurableSet_singleton _).compl
    · exact measurableSet_le measurable_const (by fun_prop : Measurable fun y:ℝ => |∑ j, a j/(y - x j)|)
  calc volume E = ∫⁻ y in E, 1 := by simp
    _ = ∫⁻ y in E, liminf (fun n => ENNReal.ofReal (F n y)) atTop := by
        apply setLIntegral_congr_fun hEm
        intro y hy; exact (hlim y hy).liminf_eq.symm
    _ ≤ ∫⁻ y, liminf (fun n => ENNReal.ofReal (F n y)) atTop := setLIntegral_le_lintegral _ _
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (F n y)) atTop := lintegral_liminf_le hFm
    _ ≤ liminf (fun n:ℕ => ENNReal.ofReal (Real.pi*∑ j, |a j|)) atTop := liminf_le_liminf (Eventually.of_forall hFb)
    _ = _ := by simp

noncomputable def FJ (J : ℕ) (v : ℝ) : ℝ := (∑ a ∈ Finset.range J, Real.cos (a*v))^2 + (∑ a ∈ Finset.range J, Real.sin (a*v))^2

lemma FJ_nonneg (J : ℕ) (v : ℝ) : 0 ≤ FJ J v := by unfold FJ; positivity

lemma FJ_expand (J : ℕ) (v : ℝ) : FJ J v = ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J, Real.cos (((a:ℝ)-b)*v) := by
  unfold FJ
  rw [pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [sub_mul, Real.cos_sub]

lemma FJ_le (J : ℕ) (v : ℝ) : FJ J v ≤ (J:ℝ)^2 := by
  rw [FJ_expand]
  calc _ ≤ ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J, (1:ℝ) := by gcongr; exact Real.cos_le_one _
    _ = _ := by simp; ring

lemma FJ_mul (J : ℕ) (v : ℝ) : FJ J v * (1 - Real.cos v) = 1 - Real.cos (J*v) := by
  have h := geom_sum_mul (Complex.exp (v*Complex.I)) J
  have e : ∀ θ:ℝ, Complex.normSq (Complex.exp (θ*Complex.I) - 1) = 2*(1-Real.cos θ) := by
    intro θ
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hp : ∀ a:ℕ, (Complex.exp (v*Complex.I))^a = Complex.exp (((a*v:ℝ):ℂ)*Complex.I) := by
    intro a; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [hp] at h
  have h2 := congrArg Complex.normSq h
  rw [Complex.normSq_mul, e, e, Complex.normSq_apply, Complex.re_sum, Complex.im_sum] at h2
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h2
  unfold FJ
  linarith

lemma bern_two : (Polynomial.bernoulli 2) = Polynomial.X^2 - Polynomial.X + Polynomial.C (1/6) := by
  have h2 : Polynomial.C (2⁻¹:ℚ) * 2 = 1 := by
    rw [show (2:Polynomial ℚ) = Polynomial.C 2 from rfl, ← Polynomial.C_mul]; norm_num
  simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli, bernoulli'_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  try linear_combination (-Polynomial.X) * h2

lemma four_sum (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : HasSum (fun n:ℕ => (1-Real.cos (n*v))/(n:ℝ)^2) (Real.pi*v/2 - v^2/4) := by
  have hpi := Real.pi_gt_three
  have key : ∀ w:ℝ, 0 ≤ w → w ≤ 1 → HasSum (fun n:ℕ => 1/(n:ℝ)^2*Real.cos (n*w)) (w^2/4 - Real.pi*w/2+Real.pi^2/6) := by
    intro w h0 h1
    have := hasSum_one_div_nat_pow_mul_cos (k := 1) (by norm_num) (x := w/(2*Real.pi)) ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    convert this using 1
    · funext n; congr 2; field_simp
    · simp [bern_two, Nat.factorial]
      field_simp
      ring
  have h2 := (key 0 le_rfl zero_le_one).sub (key v h0 h1)
  have e : (fun n:ℕ => (1-Real.cos (n*v))/(n:ℝ)^2) = fun b:ℕ => 1/(b:ℝ)^2*Real.cos (b*0) - 1/(b:ℝ)^2*Real.cos (b*v) := by
    funext n; rw [mul_zero, Real.cos_zero]; ring
  rw [e, show Real.pi*v/2 - v^2/4 = (0:ℝ)^2/4 - Real.pi*0/2+Real.pi^2/6 - (v^2/4 - Real.pi*v/2+Real.pi^2/6) by ring]
  exact h2

noncomputable def kk (M : ℕ) (v : ℝ) : ℝ := (1/Real.pi) * ∑ j ∈ Finset.range M, FJ (j+1) v/((j:ℝ)+1)^2

lemma kk_nonneg (M : ℕ) (v : ℝ) : 0 ≤ kk M v := by
  unfold kk
  have := Real.pi_pos
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => div_nonneg (FJ_nonneg _ _) (by positivity))

lemma kk_le_M (M : ℕ) (v : ℝ) : kk M v ≤ M := by
  unfold kk
  have h : (∑ j ∈ Finset.range M, FJ (j+1) v/((j:ℝ)+1)^2 : ℝ) ≤ (M:ℝ) := by
    calc (∑ j ∈ Finset.range M, FJ (j+1) v/((j:ℝ)+1)^2 : ℝ) ≤ ∑ j ∈ Finset.range M, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [div_le_one (by positivity)]
          have := FJ_le (j+1) v; push_cast at this; exact this
      _ = (M:ℝ) := by simp
  have h2 : 1/Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have h3 : 0 ≤ ∑ j ∈ Finset.range M, FJ (j+1) v/((j:ℝ)+1)^2 := Finset.sum_nonneg fun j _ => div_nonneg (FJ_nonneg _ _) (by positivity)
  nlinarith

lemma kk_even (M : ℕ) (v : ℝ) : kk M (-v) = kk M v := by simp [kk, FJ]

lemma kk_cont (M : ℕ) : Continuous (kk M) := by unfold kk FJ; fun_prop

lemma kk_mul (M : ℕ) (v : ℝ) : kk M v*(1-Real.cos v) = (1/Real.pi)*∑ n ∈ Finset.range (M+1), (1-Real.cos (n*v))/(n:ℝ)^2 := by
  rw [Finset.sum_range_succ']
  unfold kk
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, sub_self, zero_div, add_zero]
  apply Finset.sum_congr rfl; intro j _
  rw [div_mul_eq_mul_div, FJ_mul]; push_cast; ring

lemma cos_facts (v : ℝ) (h0 : 0 < v) (h1 : v ≤ 1) : v^2/2 - v^3/(4*Real.pi) ≤ 1-Real.cos v ∧ 1-Real.cos v ≤ v^2/2 ∧ 0 < 1-Real.cos v := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have c1 := Real.one_sub_sq_div_two_le_cos (x := v)
  have c2 := (abs_le.1 (Real.cos_bound (x := v) (by rw [abs_of_pos h0]; exact h1))).2
  rw [abs_of_pos h0] at c2
  have c3 : v^3/(4*Real.pi) ≥ v^3/16 := by gcongr; linarith
  have c4 : v^4 ≤ v^3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have c5 : v^4 ≤ v^2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have c6 : 0 < v^3 := by positivity
  have c7 : 0 < v^2 := by positivity
  refine ⟨by nlinarith, by linarith, by nlinarith⟩

lemma kk_upper (M : ℕ) (v : ℝ) (h0 : 0 < v) (h1 : v ≤ 1) : kk M v ≤ 1/v := by
  obtain ⟨c1, c2, c3⟩ := cos_facts v h0 h1
  have hpi := Real.pi_gt_three
  have hs := four_sum v h0.le h1
  have h2 := sum_le_hasSum (Finset.range (M+1)) (fun n _ => div_nonneg (by linarith [Real.cos_le_one (n*v)]) (by positivity)) hs
  have h3 := kk_mul M v
  have h4 : kk M v*(1-Real.cos v) ≤ v/2 - v^2/(4*Real.pi) := by
    rw [h3]
    calc _ ≤ (1/Real.pi)*(Real.pi*v/2 - v^2/4) := by gcongr
      _ = _ := by field_simp
  have h5 : v/2 - v^2/(4*Real.pi) ≤ 1/v*(1-Real.cos v) := by
    calc _ = 1/v*(v^2/2 - v^3/(4*Real.pi)) := by field_simp
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_right (h4.trans h5) c3

lemma kk_lower (M : ℕ) (hM : 0 < M) (v : ℝ) (h0 : 0 < v) (h1 : v ≤ 1) : 1/v - 1 - 2/(M*v^2) ≤ kk M v := by
  obtain ⟨c1, c2, c3⟩ := cos_facts v h0 h1
  have hpi := Real.pi_gt_three
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have hs := four_sum v h0.le h1
  have h2 : ∀ N, M ≤ N → (∑ n ∈ Finset.range (N+1), (1-Real.cos (n*v))/(n:ℝ)^2 : ℝ) ≤ (∑ n ∈ Finset.range (M+1), (1-Real.cos (n*v))/(n:ℝ)^2 : ℝ) + 2*(1/(M:ℝ) - 1/(N:ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_range_succ]
      have hNp : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hM hN)
      have : (1-Real.cos (((N+1:ℕ):ℝ)*v))/((N+1:ℕ):ℝ)^2 ≤ 2*(1/(N:ℝ) - 1/((N+1:ℕ):ℝ)) := by
        push_cast
        have e : 2*(1/(N:ℝ) - 1/((N:ℝ)+1)) = 2/((N:ℝ)*(N+1)) := by field_simp; ring
        rw [e]
        have := Real.neg_one_le_cos (((N:ℝ)+1)*v)
        apply div_le_div₀ (by norm_num) (by linarith) (by positivity)
        nlinarith
      linarith
  have h3 : Real.pi*v/2 - v^2/4 ≤ (∑ n ∈ Finset.range (M+1), (1-Real.cos (n*v))/(n:ℝ)^2 : ℝ) + 2/(M:ℝ) := by
    have t := (hs.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine le_of_tendsto t ?_
    filter_upwards [eventually_ge_atTop M] with N hN
    have := h2 N hN
    have : (0:ℝ) ≤ 1/N := by positivity
    simp only [Function.comp]
    have e : 2/(M:ℝ) = 2*(1/M) := by ring
    rw [e]; linarith
  have h4 := kk_mul M v
  by_contra hcon
  push Not at hcon
  have h5 : v/2 - v^2/(4*Real.pi) - 2/(M*Real.pi) ≤ kk M v*(1-Real.cos v) := by
    rw [h4]
    calc _ = (1/Real.pi)*(Real.pi*v/2 - v^2/4 - 2/M) := by field_simp
      _ ≤ _ := by gcongr; linarith
  have h6 : kk M v*(1-Real.cos v) ≤ kk M v*(v^2/2) := mul_le_mul_of_nonneg_left c2 (kk_nonneg _ _)
  have h7 : kk M v*(v^2/2) < (1/v-1-2/(M*v^2))*(v^2/2) := by gcongr
  have h8 : (1/v-1-2/(M*v^2))*(v^2/2) = v/2 - v^2/2 - 1/M := by field_simp
  have h9 : v^2/(4*Real.pi) ≤ v^2/2 := by gcongr; linarith
  have h10 : 2/(M*Real.pi) ≤ 1/M := by
    rw [div_le_div_iff₀ (by positivity) hMp]; nlinarith
  linarith

lemma kk_int_upper (M : ℕ) (hM : 0 < M) : ∫ v in (0:ℝ)..1, kk M v ≤ 1 + Real.log M := by
  have hMp : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hi : ∀ a b, IntervalIntegrable (kk M) MeasureTheory.volume a b := fun a b => (kk_cont M).intervalIntegrable a b
  have h1M : 1/(M:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hMp
  have h0M : 0 < 1/(M:ℝ) := by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/M)) (hi (1/M) 1)]
  have a1 : ∫ v in (0:ℝ)..(1/M), kk M v ≤ 1 := by
    calc _ ≤ ∫ v in (0:ℝ)..(1/M), (M:ℝ) := intervalIntegral.integral_mono_on h0M.le (hi _ _) (by simp) (fun x _ => kk_le_M M x)
      _ = _ := by simp; field_simp
  have a2 : ∫ v in (1/(M:ℝ))..1, kk M v ≤ Real.log M := by
    calc _ ≤ ∫ v in (1/(M:ℝ))..1, 1/v := by
          apply intervalIntegral.integral_mono_on h1M (hi _ _)
          · apply intervalIntegral.intervalIntegrable_one_div
            · intro x hx; rw [Set.uIcc_of_le h1M] at hx; linarith [hx.1]
            · fun_prop
          · intro x hx; exact kk_upper M x (by linarith [hx.1]) hx.2
      _ = _ := by rw [integral_one_div_of_pos h0M one_pos]; simp
  linarith

lemma kk_int_lower (M : ℕ) (hM : 0 < M) (η : ℝ) (h1 : η ≤ 1) (h2 : 1/(M:ℝ) ≤ η) : Real.log M + Real.log η - 3 ≤ ∫ v in (0:ℝ)..η, kk M v := by
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have hi : ∀ a b, IntervalIntegrable (kk M) MeasureTheory.volume a b := fun a b => (kk_cont M).intervalIntegrable a b
  have h0M : 0 < 1/(M:ℝ) := by positivity
  have hη : 0 < η := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/M)) (hi (1/M) η)]
  have a1 : 0 ≤ ∫ v in (0:ℝ)..(1/M), kk M v := intervalIntegral.integral_nonneg h0M.le (fun x _ => kk_nonneg M x)
  have hII : IntervalIntegrable (fun v:ℝ => 1/v-1-2/(M*v^2)) MeasureTheory.volume (1/M) η := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le h2] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    have : (M:ℝ)*x^2 ≠ 0 := by positivity
    fun_prop (disch := first | exact hx0.ne' | exact this)
  have a2 : ∫ v in (1/(M:ℝ))..η, (1/v-1-2/(M*v^2)) ≤ ∫ v in (1/(M:ℝ))..η, kk M v := by
    apply intervalIntegral.integral_mono_on h2 hII (hi _ _)
    intro x hx; exact kk_lower M hM x (by linarith [hx.1]) (hx.2.trans h1)
  have a3 : ∫ v in (1/(M:ℝ))..η, (1/v-1-2/(M*v^2)) = (Real.log η - η + 2/(M*η)) - (Real.log (1/M) - 1/M + 2/(M*(1/M))) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v:ℝ => Real.log v - v + 2/(M*v)) _ hII
    intro x hx
    rw [Set.uIcc_of_le h2] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have := ((Real.hasDerivAt_log hx0.ne').sub (hasDerivAt_id' x)).add ((((hasDerivAt_id' x).const_mul (M:ℝ)).inv (by positivity)).const_mul 2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · field_simp; ring
    · simp [div_eq_mul_inv]
  have a4 : 2/(M*(1/(M:ℝ))) = 2 := by field_simp
  have a5 : 0 < 2/(M*η) := by positivity
  rw [a4, Real.log_div one_ne_zero hMp.ne', Real.log_one] at a3
  linarith

def Psd (k : ℝ → ℝ) : Prop := Continuous k ∧ Continuous (fun x => ∫ y in (-1:ℝ)..1, k (x-y)) ∧
  ∀ (N:ℕ) (w x : Fin N → ℝ) (s:ℝ), 0 ≤ (∑ i, ∑ j, w i*w j*k (x i-x j)) - 2*s*(∑ i, w i*∫ y in (-1:ℝ)..1, k (x i-y)) + s^2*∫ u in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, k (u-y)

lemma psd_cos (ω : ℝ) : Psd (fun t => Real.cos (ω*t)) := by
  set A := ∫ y in (-1:ℝ)..1, Real.cos (ω*y) with hA
  set B := ∫ y in (-1:ℝ)..1, Real.sin (ω*y) with hB
  have hc : Continuous fun y:ℝ => Real.cos (ω*y) := by fun_prop
  have hs : Continuous fun y:ℝ => Real.sin (ω*y) := by fun_prop
  have hV : ∀ x, ∫ y in (-1:ℝ)..1, Real.cos (ω*(x-y)) = Real.cos (ω*x)*A + Real.sin (ω*x)*B := by
    intro x
    have : (fun y => Real.cos (ω*(x-y))) = fun y => Real.cos (ω*x)*Real.cos (ω*y) + Real.sin (ω*x)*Real.sin (ω*y) := by
      funext y; rw [mul_sub, Real.cos_sub]
    rw [this, intervalIntegral.integral_add ((by fun_prop : Continuous fun y:ℝ => Real.cos (ω*x)*Real.cos (ω*y)).intervalIntegrable _ _) ((by fun_prop : Continuous fun y:ℝ => Real.sin (ω*x)*Real.sin (ω*y)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine ⟨by fun_prop, ?_, ?_⟩
  · simp only [hV]; fun_prop
  · intro N w x s
    simp only [hV]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun y:ℝ => Real.cos (ω*y)*A).intervalIntegrable _ _) ((by fun_prop : Continuous fun y:ℝ => Real.sin (ω*y)*B).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← hA, ← hB]
    have e1 : ∑ i, ∑ j, w i*w j*Real.cos (ω*(x i-x j)) = (∑ i, w i*Real.cos (ω*x i))^2 + (∑ i, w i*Real.sin (ω*x i))^2 := by
      rw [pow_two, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [mul_sub, Real.cos_sub]; ring
    have e2 : ∑ i, w i*(Real.cos (ω*x i)*A + Real.sin (ω*x i)*B) = (∑ i, w i*Real.cos (ω*x i))*A + (∑ i, w i*Real.sin (ω*x i))*B := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e1, e2]
    nlinarith [sq_nonneg ((∑ i, w i*Real.cos (ω*x i)) - s*A), sq_nonneg ((∑ i, w i*Real.sin (ω*x i)) - s*B)]

lemma psd_add {k l : ℝ → ℝ} (hk : Psd k) (hl : Psd l) : Psd (fun t => k t + l t) := by
  obtain ⟨k1, k2, k3⟩ := hk
  obtain ⟨l1, l2, l3⟩ := hl
  have hV : ∀ x, ∫ y in (-1:ℝ)..1, (k (x-y) + l (x-y)) = (∫ y in (-1:ℝ)..1, k (x-y)) + ∫ y in (-1:ℝ)..1, l (x-y) := by
    intro x
    exact intervalIntegral.integral_add ((k1.comp (by fun_prop : Continuous fun y:ℝ => x-y)).intervalIntegrable _ _) ((l1.comp (by fun_prop : Continuous fun y:ℝ => x-y)).intervalIntegrable _ _)
  refine ⟨k1.add l1, ?_, ?_⟩
  · simp only [hV]; exact k2.add l2
  · intro N w x s
    simp only [hV]
    rw [intervalIntegral.integral_add (k2.intervalIntegrable _ _) (l2.intervalIntegrable _ _)]
    simp only [mul_add, Finset.sum_add_distrib]
    linarith [k3 N w x s, l3 N w x s]

lemma psd_smul {k : ℝ → ℝ} (hk : Psd k) (c : ℝ) (hc : 0 ≤ c) : Psd (fun t => c*k t) := by
  obtain ⟨k1, k2, k3⟩ := hk
  refine ⟨continuous_const.mul k1, ?_, ?_⟩
  · simp only [intervalIntegral.integral_const_mul]; exact continuous_const.mul k2
  · intro N w x s
    simp only [intervalIntegral.integral_const_mul]
    have := mul_nonneg hc (k3 N w x s)
    have e1 : ∑ i, ∑ j, w i*w j*(c*k (x i-x j)) = c*∑ i, ∑ j, w i*w j*k (x i-x j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, w i*(c*∫ y in (-1:ℝ)..1, k (x i-y)) = c*∑ i, w i*∫ y in (-1:ℝ)..1, k (x i-y) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]; linarith

lemma psd_sum {ι : Type} (S : Finset ι) (k : ι → ℝ → ℝ) (h : ∀ i, Psd (k i)) : Psd (fun t => ∑ i ∈ S, k i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using psd_smul (psd_cos 0) 0 le_rfl
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact psd_add (h a) ih

noncomputable def kx (M : ℕ) (t : ℝ) : ℝ := (1/2) * kk M (t/2)

lemma kx_eq (M : ℕ) (t : ℝ) : kx M t = ∑ j ∈ Finset.range M, (1/(2*Real.pi*((j:ℝ)+1)^2)) * ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (j+1), Real.cos (((a:ℝ)-b)/2*t) := by
  unfold kx kk
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [FJ_expand]
  have : ∀ a b : ℕ, Real.cos (((a:ℝ)-b)*(t/2)) = Real.cos (((a:ℝ)-b)/2*t) := by intro a b; congr 1; ring
  simp only [this]
  generalize (∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (j+1), Real.cos (((a:ℝ)-b)/2*t)) = S
  have := Real.pi_pos
  field_simp

lemma kx_psd (M : ℕ) : Psd (kx M) := by
  have : kx M = fun t => ∑ j ∈ Finset.range M, (1/(2*Real.pi*((j:ℝ)+1)^2)) * ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (j+1), Real.cos (((a:ℝ)-b)/2*t) := by
    funext t; exact kx_eq M t
  rw [this]
  have := Real.pi_pos
  exact psd_sum _ _ fun j => psd_smul (psd_sum _ _ fun a => psd_sum _ _ fun b => psd_cos _) _ (by positivity)

lemma kx_V (M : ℕ) (x : ℝ) : ∫ y in (-1:ℝ)..1, kx M (x-y) = ∫ v in ((x-1)/2)..((x+1)/2), kk M v := by
  unfold kx
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun t => kk M (t/2)) x,
    intervalIntegral.integral_comp_div (fun t => kk M t) (two_ne_zero)]
  rw [smul_eq_mul, sub_neg_eq_add]; ring

lemma kk_sym (M : ℕ) (η : ℝ) : ∫ v in (-η)..η, kk M v = 2*∫ v in (0:ℝ)..η, kk M v := by
  have hi : ∀ a b, IntervalIntegrable (kk M) MeasureTheory.volume a b := fun a b => (kk_cont M).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-η) 0) (hi 0 η)]
  have := intervalIntegral.integral_comp_neg (a := 0) (b := η) (fun v => kk M v)
  simp only [kk_even, neg_zero] at this
  rw [← this]; ring

lemma kx_energy (M : ℕ) (hM : 0 < M) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hMδ : 1/(M:ℝ) ≤ δ/2) (N : ℕ) (w z : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, w i = 0 ∨ |z i| ≤ 1-δ) :
    (Real.log M + (2*Real.log (δ/2) - 7)) * (∑ i, w i)^2 ≤ ∑ i, ∑ j, w i*w j*kx M (z i-z j) := by
  have hi : ∀ a b, IntervalIntegrable (kk M) MeasureTheory.volume a b := fun a b => (kk_cont M).intervalIntegrable a b
  set S := ∑ i, w i with hS
  have h := (kx_psd M).2.2 N w z (S/2)
  have hA : 2*(Real.log M + Real.log (δ/2) - 3)*S ≤ ∑ i, w i*∫ y in (-1:ℝ)..1, kx M (z i-y) := by
    rw [hS, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rcases hz i with h0 | h0
    · simp [h0]
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [kx_V]
      have hb := abs_le.1 h0
      calc _ ≤ 2*∫ v in (0:ℝ)..(δ/2), kk M v := by linarith [kk_int_lower M hM (δ/2) (by linarith) hMδ]
        _ = ∫ v in (-(δ/2))..(δ/2), kk M v := (kk_sym M _).symm
        _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) (Eventually.of_forall fun x => kk_nonneg M x) (hi _ _)
  have hB : ∫ u in (-1:ℝ)..1, ∫ y in (-1:ℝ)..1, kx M (u-y) ≤ 2*(2*(1+Real.log M)) := by
    calc _ ≤ ∫ u in (-1:ℝ)..1, 2*(1+Real.log M) := by
          apply intervalIntegral.integral_mono_on (by norm_num) ((kx_psd M).2.1.intervalIntegrable _ _) (by simp)
          intro u hu
          rw [kx_V]
          calc _ ≤ ∫ v in (-1:ℝ)..1, kk M v := intervalIntegral.integral_mono_interval (by linarith [hu.1]) (by linarith) (by linarith [hu.2]) (Eventually.of_forall fun x => kk_nonneg M x) (hi _ _)
            _ = 2*∫ v in (0:ℝ)..1, kk M v := kk_sym M 1
            _ ≤ _ := by linarith [kk_int_upper M hM]
      _ = _ := by rw [intervalIntegral.integral_const]; norm_num
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hw i
  have h1 := mul_le_mul_of_nonneg_left hA hS0
  have h2 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (S/2)^2)
  nlinarith

noncomputable def cT (n : ℕ) (ω x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (((ω:ℂ)*Complex.I)^k/(k.factorial:ℂ)).re * x^k
noncomputable def sT (n : ℕ) (ω x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (((ω:ℂ)*Complex.I)^k/(k.factorial:ℂ)).im * x^k

lemma taylor_cs (n : ℕ) (ω x : ℝ) (hω : |ω| ≤ ((n:ℝ)+1)/2) (hx : |x| ≤ 1) :
    |cT n ω x - Real.cos (ω*x)| ≤ |ω|^n/n.factorial*2 ∧ |sT n ω x - Real.sin (ω*x)| ≤ |ω|^n/n.factorial*2 := by
  set z : ℂ := ((ω*x:ℝ):ℂ)*Complex.I with hz
  have hzn : ‖z‖ ≤ |ω| := by
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg ω]
  have h1 := Complex.exp_bound' (x := z) (n := n) (by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
  have h2 : ‖Complex.exp z - ∑ m ∈ Finset.range n, z^m/(m.factorial:ℂ)‖ ≤ |ω|^n/n.factorial*2 := by
    refine h1.trans ?_; gcongr
  have e : ∀ m:ℕ, z^m/(m.factorial:ℂ) = (((ω:ℂ)*Complex.I)^m/(m.factorial:ℂ)) * ((x^m:ℝ):ℂ) := by
    intro m; rw [hz]; push_cast; ring
  have hre : (Complex.exp z - ∑ m ∈ Finset.range n, z^m/(m.factorial:ℂ)).re = Real.cos (ω*x) - cT n ω x := by
    rw [Complex.sub_re, hz, Complex.exp_ofReal_mul_I_re, ← hz, Complex.re_sum]
    simp only [e, Complex.re_mul_ofReal]; rfl
  have him : (Complex.exp z - ∑ m ∈ Finset.range n, z^m/(m.factorial:ℂ)).im = Real.sin (ω*x) - sT n ω x := by
    rw [Complex.sub_im, hz, Complex.exp_ofReal_mul_I_im, ← hz, Complex.im_sum]
    simp only [e, Complex.im_mul_ofReal]; rfl
  constructor
  · rw [abs_sub_comm, ← hre]; exact (Complex.abs_re_le_norm _).trans h2
  · rw [abs_sub_comm, ← him]; exact (Complex.abs_im_le_norm _).trans h2

noncomputable def kp (M n : ℕ) (x y : ℝ) : ℝ := ∑ j ∈ Finset.range M, (1/(2*Real.pi*((j:ℝ)+1)^2)) * ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (j+1),
  (cT n (((a:ℝ)-b)/2) x * cT n (((a:ℝ)-b)/2) y + sT n (((a:ℝ)-b)/2) x * sT n (((a:ℝ)-b)/2) y)

lemma prod_close (c C c' C' e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (hC : |C| ≤ 1) (hC' : |C'| ≤ 1) (h : |c-C| ≤ e) (h' : |c'-C'| ≤ e) : |c*c'-C*C'| ≤ 3*e := by
  have e1 : c*c'-C*C' = (c-C)*(c'-C') + (c-C)*C' + C*(c'-C') := by ring
  rw [e1]
  have a1 : |(c-C)*(c'-C')| ≤ e*1 := by rw [abs_mul]; exact mul_le_mul h (h'.trans he1) (abs_nonneg _) he
  have a2 : |(c-C)*C'| ≤ e*1 := by rw [abs_mul]; exact mul_le_mul h hC' (abs_nonneg _) he
  have a3 : |C*(c'-C')| ≤ 1*e := by rw [abs_mul]; exact mul_le_mul hC h' (abs_nonneg _) (by norm_num)
  have := abs_add_le ((c-C)*(c'-C') + (c-C)*C') (C*(c'-C'))
  have := abs_add_le ((c-C)*(c'-C')) ((c-C)*C')
  linarith

lemma kp_close (M n : ℕ) (hMn : M ≤ n) (e : ℝ) (he : ((M:ℝ)/2)^n/n.factorial*2 ≤ e) (he1 : e ≤ 1) (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |kp M n x y - kx M (x-y)| ≤ M*e := by
  have he0 : 0 ≤ e := le_trans (by positivity) he
  have hpi := Real.pi_gt_three
  rw [kx_eq, kp, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range M, e := by
        apply Finset.sum_le_sum; intro j hj
        have hjM : ((j:ℝ)+1) ≤ M := by exact_mod_cast Finset.mem_range.1 hj
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        have h1 : |∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (j+1),
  (cT n (((a:ℝ)-b)/2) x * cT n (((a:ℝ)-b)/2) y + sT n (((a:ℝ)-b)/2) x * sT n (((a:ℝ)-b)/2) y) - ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (j+1), Real.cos (((a:ℝ)-b)/2*(x-y))| ≤ ((j:ℝ)+1)^2*(6*e) := by
          rw [← Finset.sum_sub_distrib]
          simp only [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (j+1), (6*e) := by
                apply Finset.sum_le_sum; intro a ha
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                apply Finset.sum_le_sum; intro b hb
                have ha' : (a:ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
                have hb' : (b:ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
                have ha0 : (0:ℝ) ≤ a := by positivity
                have hb0 : (0:ℝ) ≤ b := by positivity
                have hMn' : (M:ℝ) ≤ n := by exact_mod_cast hMn
                set ω := ((a:ℝ)-b)/2 with hω
                have h2 : |ω| ≤ (M:ℝ)/2 := by rw [abs_le]; constructor <;> (rw [hω]; linarith)
                have h3 : |ω|^n/n.factorial*2 ≤ e := by refine le_trans ?_ he; gcongr
                obtain ⟨t1, t2⟩ := taylor_cs n ω x (by linarith) hx
                obtain ⟨t3, t4⟩ := taylor_cs n ω y (by linarith) hy
                have p1 := prod_close _ _ _ _ e he0 he1 (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (t1.trans h3) (t3.trans h3)
                have p2 := prod_close _ _ _ _ e he0 he1 (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (t2.trans h3) (t4.trans h3)
                rw [mul_sub, Real.cos_sub]
                rw [add_sub_add_comm]
                have := abs_add_le (cT n ω x * cT n ω y - Real.cos (ω*x)*Real.cos (ω*y)) (sT n ω x * sT n ω y - Real.sin (ω*x)*Real.sin (ω*y))
                linarith
            _ = _ := by simp; ring
        calc _ ≤ 1/(2*Real.pi*((j:ℝ)+1)^2) * (((j:ℝ)+1)^2*(6*e)) := by gcongr
          _ = 3/Real.pi*e := by field_simp; ring
          _ ≤ 1*e := by gcongr; rw [div_le_one (by positivity)]; exact hpi.le
          _ = e := one_mul e
    _ = _ := by simp

lemma kp_symm (M n : ℕ) (x y : ℝ) : kp M n x y = kp M n y x := by
  unfold kp
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma kernel_exists (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ K : ℝ → ℝ → ℝ,
    (∀ x, ∃ c : Fin n → ℝ, ∀ y, K x y = ∑ k, c k * y^(k:ℕ)) ∧ (∀ x y, K x y = K y x) ∧
    (∀ x y, |x| ≤ 1 → |y| ≤ 1 → 0 < K x y) ∧ (∀ x y, |x| ≤ 1 → |y| ≤ 1 → K x y * |x-y| ≤ 1) ∧
    (∀ (ι : Type) [Fintype ι] (w z : ι → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i = 0 ∨ |z i| ≤ 1-δ) →
      (Real.log n - C)*(∑ i, w i)^2 ≤ ∑ i, ∑ j, w i*w j*K (z i) (z j)) := by
  set c0 := 2*Real.log (δ/2) - 7 with hc0
  have hc0n : c0 ≤ 0 := by have := Real.log_nonpos (by positivity : 0 ≤ δ/2) (by linarith); linarith
  refine ⟨Real.log 8 - c0 + 6, ?_⟩
  have ev1 : Tendsto (fun n:ℕ => 2*((n:ℝ)^2*(1/2:ℝ)^n)) atTop (𝓝 (2*0)) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by norm_num [abs_of_pos])).const_mul 2
  rw [mul_zero] at ev1
  have ev2 : Tendsto (fun n:ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ev1.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), ev2.eventually_ge_atTop (Real.log 8 - c0), eventually_ge_atTop 8, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (16/δ)] with n h1 h2 h3 h4
  set M := n/4 with hM
  have hn8 : (8:ℝ) ≤ n := by exact_mod_cast h3
  have hM1 : (M:ℝ) ≤ n/4 := by rw [hM]; exact Nat.cast_div_le
  have hM2 : (n:ℝ)/8 ≤ M := by
    have : n ≤ 8*M := by omega
    have : (n:ℝ) ≤ 8*M := by exact_mod_cast this
    linarith
  have hMpos : 0 < M := by omega
  have hMr : (0:ℝ) < M := by exact_mod_cast hMpos
  have hnr : (0:ℝ) < n := by linarith
  set e := ((M:ℝ)/2)^n/n.factorial*2 with he
  have he0 : 0 < e := by positivity
  have he2 : e ≤ 2*(1/2:ℝ)^n := by
    have q1 : ((M:ℝ)/2)^n ≤ (n:ℝ)^n*(1/8)^n := by rw [← mul_pow]; gcongr; linarith
    have q2 := Real.pow_div_factorial_le_exp (n:ℝ) hnr.le n
    have q3 : Real.exp n ≤ 4^n := by
      rw [← Real.exp_one_pow]; gcongr; linarith [Real.exp_one_lt_d9]
    calc e ≤ ((n:ℝ)^n*(1/8)^n)/n.factorial*2 := by rw [he]; gcongr
      _ = ((n:ℝ)^n/n.factorial)*(1/8)^n*2 := by ring
      _ ≤ 4^n*(1/8)^n*2 := by gcongr; exact q2.trans q3
      _ = _ := by rw [← mul_pow]; norm_num; ring
  have hηn : (M*e)*n ≤ 1 := by
    have : (M*e)*n ≤ 2*((n:ℝ)^2*(1/2:ℝ)^n) := by
      calc (M*e)*n ≤ (n*(2*(1/2:ℝ)^n))*n := by gcongr; omega
        _ = _ := by ring
    linarith
  set η := (M:ℝ)*e with hη
  have hη0 : 0 < η := by positivity
  have he1 : e ≤ 1 := by
    have : e*1 ≤ η*n := by
      calc e*1 ≤ e*(M*n) := by gcongr; have : (1:ℝ) ≤ M := by exact_mod_cast hMpos
                               nlinarith
        _ = _ := by rw [hη]; ring
    linarith
  have hclose := kp_close M n (by omega) e le_rfl he1
  have hd : 0 < 1+6*η := by positivity
  have hMδ : 1/(M:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ hMr]
    rw [div_le_iff₀ hδ] at h4
    nlinarith
  refine ⟨fun x y => (1+6*η)⁻¹*(kp M n x y + 2*η), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    set V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range (fun k:Fin n => fun y:ℝ => y^(k:ℕ))) with hV
    have hmon : ∀ k, k < n → (fun y:ℝ => y^k) ∈ V := fun k hk => Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    have hsm : ∀ (c:ℝ) (f : ℝ → ℝ), f ∈ V → (fun y => c*f y) ∈ V := fun c f hf => V.smul_mem c hf
    have hsum : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ), (∀ i ∈ S, f i ∈ V) → (fun y => ∑ i ∈ S, f i y) ∈ V := by
      intro S f hf
      have := V.sum_mem hf
      convert this using 1
      funext y; simp
    have hadd : ∀ (f g : ℝ → ℝ), f ∈ V → g ∈ V → (fun y => f y + g y) ∈ V := fun f g hf hg => V.add_mem hf hg
    have hcT : ∀ ω, (fun y => cT n ω y) ∈ V := fun ω => hsum _ _ fun i hi => hsm _ _ (hmon i (Finset.mem_range.1 hi))
    have hsT : ∀ ω, (fun y => sT n ω y) ∈ V := fun ω => hsum _ _ fun i hi => hsm _ _ (hmon i (Finset.mem_range.1 hi))
    have hconst : (fun _:ℝ => 2*η) ∈ V := by
      have := hsm (2*η) _ (hmon 0 (by omega))
      simpa using this
    have hall : (fun y => (1+6*η)⁻¹*(kp M n x y + 2*η)) ∈ V := by
      apply hsm
      apply hadd _ _ _ hconst
      apply hsum; intro j _
      apply hsm
      apply hsum; intro a _
      apply hsum; intro b _
      exact hadd _ _ (hsm _ _ (hcT _)) (hsm _ _ (hsT _))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hall
    refine ⟨c, fun y => ?_⟩
    have := congrFun hc y
    show (1+6*η)⁻¹*(kp M n x y + 2*η) = _
    rw [← this]; simp
  · intro x y; simp only [kp_symm M n x y]
  · intro x y hx hy
    have := (abs_le.1 (hclose x y hx hy)).1
    have h0 : 0 ≤ kx M (x-y) := by unfold kx; have := kk_nonneg M ((x-y)/2); positivity
    exact mul_pos (inv_pos.2 hd) (by linarith)
  · intro x y hx hy
    have h5 := (abs_le.1 (hclose x y hx hy)).2
    have hxy : |x-y| ≤ 2 := (abs_sub x y).trans (by linarith)
    have h6 : kx M (x-y)*|x-y| ≤ 1 := by
      rcases eq_or_ne x y with h | h
      · simp [h]
      · have hp : 0 < |x-y| := abs_pos.2 (sub_ne_zero.2 h)
        have : kx M (x-y) = 1/2*kk M (|x-y|/2) := by
          unfold kx
          rcases abs_choice (x-y) with h | h <;> rw [h]
          rw [neg_div, kk_even]
        rw [this]
        have := kk_upper M (|x-y|/2) (by positivity) (by linarith)
        calc 1/2*kk M (|x-y|/2)*|x-y| ≤ 1/2*(1/(|x-y|/2))*|x-y| := by gcongr
          _ = 1 := by field_simp
    have h7 : (kp M n x y + 2*η)*|x-y| ≤ 1+6*η := by
      calc _ ≤ (kx M (x-y) + 3*η)*|x-y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ = kx M (x-y)*|x-y| + 3*η*|x-y| := by ring
        _ ≤ 1 + 3*η*2 := by gcongr
        _ = _ := by ring
    rw [mul_assoc, inv_mul_le_iff₀ hd, mul_one]; exact h7
  · intro ι _ w z hw hz
    have hen : (Real.log M + c0) * (∑ i, w i)^2 ≤ ∑ i, ∑ j, w i*w j*kx M (z i-z j) := by
      let eq := (Fintype.equivFin ι).symm
      have := kx_energy M hMpos δ hδ hδ1 hMδ (Fintype.card ι) (w ∘ eq) (z ∘ eq) (fun i => hw _) (fun i => hz _)
      simp only [Function.comp] at this
      rw [Equiv.sum_comp eq w] at this
      refine this.trans (le_of_eq ?_)
      rw [← Equiv.sum_comp eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp eq]
    have h8 : (1+6*η)⁻¹*∑ i, ∑ j, w i*w j*kx M (z i-z j) ≤ ∑ i, ∑ j, w i*w j*((1+6*η)⁻¹*(kp M n (z i) (z j) + 2*η)) := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
      rcases hz i with h | h
      · simp [h]
      rcases hz j with h' | h'
      · simp [h']
      have := (abs_le.1 (hclose (z i) (z j) (by linarith) (by linarith))).1
      calc _ = w i*w j*((1+6*η)⁻¹*kx M (z i-z j)) := by ring
        _ ≤ _ := by
          have := hw i
          have := hw j
          gcongr
          linarith
    refine le_trans ?_ h8
    have h9 : Real.log n - Real.log 8 ≤ Real.log M := by
      rw [← Real.log_div hnr.ne' (by norm_num)]; exact Real.log_le_log (by positivity) hM2
    set L := Real.log n - Real.log 8 + c0 with hL
    have hL0 : 0 ≤ L := by linarith
    have hLn : L ≤ n := by
      have := Real.log_le_sub_one_of_pos hnr
      have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      linarith
    have h10 : Real.log n - (Real.log 8 - c0 + 6) ≤ (1+6*η)⁻¹*L := by
      rw [inv_mul_eq_div, le_div_iff₀ hd]
      have : η*L ≤ 1 := le_trans (by gcongr) hηn
      have e1 : Real.log n - (Real.log 8 - c0 + 6) = L - 6 := by rw [hL]; ring
      rw [e1]; nlinarith
    calc _ ≤ ((1+6*η)⁻¹*L)*(∑ i, w i)^2 := by gcongr
      _ = (1+6*η)⁻¹*(L*(∑ i, w i)^2) := by ring
      _ ≤ (1+6*η)⁻¹*((Real.log M + c0)*(∑ i, w i)^2) := by gcongr; linarith
      _ ≤ _ := by gcongr

lemma hull_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  set d := Module.finrank ℝ E + 1 with hd
  have hc : IsCompact ((stdSimplex ℝ (Fin d)) ×ˢ (Set.univ.pi (fun _ : Fin d => S))) :=
    (isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi fun _ => hS)
  have hf : Continuous (fun q : (Fin d → ℝ) × (Fin d → E) => ∑ i, q.1 i • q.2 i) := by fun_prop
  have := hc.image hf
  convert this using 1
  ext x
  constructor
  · intro hx
    rw [convexHull_eq_union] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, hts, ai, hxt⟩ := hx
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxt
    have hcard : Fintype.card t ≤ Fintype.card (Fin d) := by
      rw [Fintype.card_fin]
      exact ai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hne : Nonempty t := by
      rcases t.eq_empty_or_nonempty with h | h
      · subst h; simp at hw1
      · exact h.to_subtype
    have hinv : ∀ y : t, Function.invFun e (e y) = y := Function.leftInverse_invFun e.injective
    classical
    set w' : Fin d → ℝ := fun i => if i ∈ Set.range e then w (Function.invFun e i : t) else 0 with hw'
    have hw'e : ∀ y : t, w' (e y) = w y := by intro y; simp [hw', hinv]
    refine ⟨(w', fun i => ((Function.invFun e i : t) : E)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i; simp only [hw']; split_ifs
      · exact hw0 _ (Subtype.coe_prop _)
      · exact le_rfl
    · rw [← hw1, ← Finset.sum_coe_sort t]
      symm
      apply Fintype.sum_of_injective e e.injective
      · intro i hi; simp only [hw']; rw [if_neg hi]
      · intro y; exact (hw'e y).symm
    · intro i _; exact hts (Subtype.coe_prop _)
    · show ∑ i, w' i • ((Function.invFun e i : t) : E) = x
      rw [← hwx, ← Finset.sum_coe_sort t]
      symm
      apply Fintype.sum_of_injective e e.injective
      · intro i hi; simp only [hw']; rw [if_neg hi, zero_smul]
      · intro y; rw [hw'e, hinv]
  · rintro ⟨⟨w, z⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => h1 i) h2 (fun i _ => subset_convexHull ℝ S (h3 i trivial))

/-- existence of the majorant polynomial -/
lemma majorant {n : ℕ} (hn : 0 < n) (X ν : Fin n → ℝ) (hX : ∀ i, |X i| ≤ 1) (hν : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    (δ D s0 : ℝ) (hδ : 0 < δ) (hs0 : 0 < s0) (hDs : 1 < D * s0) (K : ℝ → ℝ → ℝ)
    (h1 : ∀ x, ∃ c : Fin n → ℝ, ∀ y, K x y = ∑ k, c k * y^(k:ℕ)) (h2 : ∀ x y, K x y = K y x)
    (h3 : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → 0 < K x y)
    (h5 : ∀ (ι : Type) [Fintype ι] (w z : ι → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i = 0 ∨ |z i| ≤ 1-δ) →
      D*(∑ i, w i)^2 ≤ ∑ i, ∑ j, w i*w j*K (z i) (z j)) :
    ∃ Q : Polynomial ℝ, Q.degree < n ∧ (∀ y, |y| ≤ 1 → 0 ≤ Q.eval y) ∧ (∀ y, |y| ≤ 1-δ → 1 ≤ Q.eval y * ∑ j, ν j * K y (X j)) ∧
      ∑ j, ν j * Q.eval (X j) = s0 := by
  set Kν : ℝ → ℝ := fun y => ∑ j, ν j * K y (X j) with hKν
  have hKpos : ∀ y, |y| ≤ 1 → 0 < Kν y := by
    intro y hy
    apply Finset.sum_pos' (fun j _ => mul_nonneg (hν j) (h3 y _ hy (hX j)).le)
    by_contra hcon
    push Not at hcon
    have : ∀ j, ν j = 0 := by
      intro j
      have h := hcon j (Finset.mem_univ j)
      have := h3 y _ hy (hX j)
      nlinarith [hν j]
    simp [this] at hν1
  have hKc : Continuous Kν := by
    apply continuous_finsetSum; intro j _
    obtain ⟨c, hc⟩ := h1 (X j)
    have : (fun y => ν j * K y (X j)) = fun y => ν j * ∑ k, c k * y^(k:ℕ) := by funext y; rw [h2, hc]
    rw [this]; fun_prop
  set v : ℝ → (Fin n → ℝ) := fun y k => y^(k:ℕ) with hv
  have hvc : Continuous v := by simp only [hv]; fun_prop
  set S0 : Set ((Fin n → ℝ) × ℝ) := ((fun y => (v y, (0:ℝ))) '' Set.Icc (-1:ℝ) 1) ∪ ((fun y => (v y, (Kν y)⁻¹)) '' Set.Icc (-(1-δ)) (1-δ)) with hS0
  have hScomp : IsCompact S0 := by
    apply IsCompact.union
    · exact isCompact_Icc.image (by fun_prop)
    · apply isCompact_Icc.image_of_continuousOn
      apply hvc.continuousOn.prodMk
      apply hKc.continuousOn.inv₀
      intro y hy
      have := abs_le.2 hy
      exact (hKpos y (by linarith)).ne'
  set a : Fin n → ℝ := fun k => ∑ j, ν j * (X j)^(k:ℕ) with ha
  have ha0 : (a, (0:ℝ)) ∈ convexHull ℝ S0 := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin n, inferInstance, ν, fun j => (v (X j), 0), hν, hν1, ?_, ?_⟩
    · intro j; left; exact ⟨X j, abs_le.1 (hX j), rfl⟩
    · ext k
      · simp [Prod.fst_sum, Finset.sum_apply, ha, hv]
      · simp [Prod.snd_sum]
  have hp : (a, s0) ∉ convexHull ℝ S0 := by
    intro hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := hmem
    have hch : ∀ i, ∃ y g : ℝ, |y| ≤ 1 ∧ 0 ≤ g ∧ z i = (v y, g) ∧ (g = 0 ∨ |y| ≤ 1-δ) ∧ g*(g*Kν y) = g := by
      intro i
      rcases hz i with ⟨y, hy, hy2⟩ | ⟨y, hy, hy2⟩
      · exact ⟨y, 0, abs_le.2 hy, le_rfl, hy2.symm, Or.inl rfl, by ring⟩
      · have h := abs_le.2 hy
        have h' : |y| ≤ 1 := by linarith
        have hpos := hKpos y h'
        exact ⟨y, (Kν y)⁻¹, h', (inv_pos.2 hpos).le, hy2.symm, Or.inr h, by field_simp⟩
    choose y g hy1 hg0 hzi hor hgK using hch
    have hs2 : ∑ i, w i * g i = s0 := by
      have := congrArg Prod.snd hsum
      simpa [Prod.snd_sum, hzi] using this
    have hm : ∀ k : Fin n, ∑ i, w i * (y i)^(k:ℕ) = a k := by
      intro k
      have := congrFun (congrArg Prod.fst hsum) k
      simpa [Prod.fst_sum, hzi, hv] using this
    have hKμ : ∀ x, ∑ j, w j * K x (y j) = Kν x := by
      intro x
      obtain ⟨c, hc⟩ := h1 x
      simp only [hKν, hc, Finset.mul_sum]
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      have := hm k
      simp only [ha] at this
      calc _ = c k * ∑ i, w i * (y i)^(k:ℕ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hE := h5 ι (fun i => w i * g i) y (fun i => mul_nonneg (hw0 i) (hg0 i)) (fun i => (hor i).imp (fun h => by simp [h]) id)
    rw [hs2] at hE
    have hE2 : ∑ i, ∑ j, w i*g i*(w j*g j)*K (y i) (y j) ≤ ∑ i, ∑ j, w i*w j*(g i)^2*K (y i) (y j) := by
      have hsw : ∑ i, ∑ j, w i*w j*(g j)^2*K (y i) (y j) = ∑ i, ∑ j, w i*w j*(g i)^2*K (y i) (y j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h2 (y j) (y i)]; ring
      have hnn : 0 ≤ ∑ i, ∑ j, w i*w j*(g i - g j)^2*K (y i) (y j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (sq_nonneg _)) (h3 _ _ (hy1 i) (hy1 j)).le
      have hex : ∑ i, ∑ j, w i*w j*(g i - g j)^2*K (y i) (y j) = ∑ i, ∑ j, w i*w j*(g i)^2*K (y i) (y j) + ∑ i, ∑ j, w i*w j*(g j)^2*K (y i) (y j) - 2*∑ i, ∑ j, w i*g i*(w j*g j)*K (y i) (y j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hE3 : ∑ i, ∑ j, w i*w j*(g i)^2*K (y i) (y j) = s0 := by
      rw [← hs2]
      apply Finset.sum_congr rfl; intro i _
      calc _ = w i*(g i)^2*∑ j, w j*K (y i) (y j) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = w i*(g i*(g i*Kν (y i))) := by rw [hKμ]; ring
        _ = _ := by rw [hgK]
    nlinarith
  obtain ⟨φ, r, hφ1, hφ2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S0) (hull_compact hScomp).isClosed hp
  have hφ : ∀ (u : Fin n → ℝ) (s : ℝ), φ (u, s) = (∑ k, u k * φ (Pi.single k 1, 0)) + s * φ (0, 1) := by
    intro u s
    have e1 : ((u, s) : (Fin n → ℝ) × ℝ) = (∑ k, u k • ((Pi.single k (1:ℝ), (0:ℝ)) : (Fin n → ℝ) × ℝ)) + s • ((0, 1) : (Fin n → ℝ) × ℝ) := by
      ext k
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [e1, map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul]
  set c := φ (0, 1) with hc
  set b : Fin n → ℝ := fun k => φ (Pi.single k 1, 0) with hb
  have q1 := (hφ1 _ ha0).trans hφ2
  rw [hφ, hφ] at q1
  have hcpos : 0 < c := by
    have : 0 < s0*c := by linarith
    exact (mul_pos_iff_of_pos_left hs0).1 this
  set A := ∑ k, a k * b k with hA
  set Q : Polynomial ℝ := Polynomial.C ((A + s0*c)/c) - ∑ k : Fin n, Polynomial.C (b k/c) * Polynomial.X^(k:ℕ) with hQ
  have hQe : ∀ y, Q.eval y = ((A + s0*c) - ∑ k, (v y k) * b k)/c := by
    intro y
    simp only [hQ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [sub_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp only [hv]; ring
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hn)
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe n)]
      intro k _
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast k.2)
  · intro y hy
    rw [hQe]
    have := (hφ1 _ (subset_convexHull ℝ S0 (Or.inl ⟨y, abs_le.1 hy, rfl⟩))).trans hφ2
    rw [hφ, hφ] at this
    apply div_nonneg _ hcpos.le
    linarith
  · intro y hy
    have hpos := hKpos y (by linarith)
    have := (hφ1 _ (subset_convexHull ℝ S0 (Or.inr ⟨y, abs_le.1 hy, rfl⟩))).trans hφ2
    rw [hφ, hφ] at this
    have h : (Kν y)⁻¹ ≤ Q.eval y := by
      rw [hQe, le_div_iff₀ hcpos]; linarith
    calc (1:ℝ) = (Kν y)⁻¹*Kν y := by field_simp
      _ ≤ _ := by gcongr
  · simp only [hQe]
    have e1 : ∑ j, ν j*(∑ k, v (X j) k * b k) = A := by
      simp only [hA, ha, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by simp only [hv]; ring
    have e2 : ∑ j, ν j*(((A + s0*c) - ∑ k, (v (X j) k) * b k)/c) = ((∑ j, ν j)*(A+s0*c) - ∑ j, ν j*(∑ k, v (X j) k * b k))/c := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, hν1, e1]
    field_simp; ring

lemma lower_core {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) (hX : IsRow X)
    (δ D s0 u : ℝ) (hδ : 0 < δ) (hs0 : 0 < s0) (hu : 0 < u) (hDs : 1 < D * s0) (K : ℝ → ℝ → ℝ)
    (h1 : ∀ x, ∃ c : Fin n → ℝ, ∀ y, K x y = ∑ k, c k * y^(k:ℕ)) (h2 : ∀ x y, K x y = K y x)
    (h3 : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → 0 < K x y) (h4 : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → K x y * |x-y| ≤ 1)
    (h5 : ∀ (ι : Type) [Fintype ι] (w z : ι → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i = 0 ∨ |z i| ≤ 1-δ) →
      D*(∑ i, w i)^2 ≤ ∑ i, ∑ j, w i*w j*K (z i) (z j)) :
    MeasureTheory.volume {y : ℝ | |y| ≤ 1-δ ∧ (∀ j, y ≠ X j) ∧ lebesgueFunction X y ≤ u} ≤ ENNReal.ofReal (Real.pi*(u*s0)) := by
  obtain ⟨hinj, hXI⟩ := hX
  have hX1 : ∀ i, |X i| ≤ 1 := fun i => abs_le.2 (hXI i)
  set σ : Fin n → ℝ := fun j => (∏ i ∈ Finset.univ.erase j, (X j - X i))⁻¹ with hσ
  have hσ0 : ∀ j, σ j ≠ 0 := by
    intro j
    apply inv_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hi) (hinj h).symm
  set S := ∑ j, |σ j| with hS
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hSpos : 0 < S := Finset.sum_pos (fun j _ => abs_pos.2 (hσ0 j)) Finset.univ_nonempty
  obtain ⟨Q, hQd, hQ0, hQ1, hQs⟩ := majorant hn X (fun j => |σ j|/S) hX1 (fun j => by positivity)
    (by rw [← Finset.sum_div]; exact div_self hSpos.ne') δ D s0 hδ hs0 hDs K h1 h2 h3 h5
  have hw := weak_one (fun j => u*(Q.eval (X j)*σ j/S)) X
  have hsum : ∑ j, |u*(Q.eval (X j)*σ j/S)| = u*s0 := by
    rw [← hQs, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hu, abs_of_pos hSpos, abs_of_nonneg (hQ0 _ (hX1 j))]; ring
  rw [hsum] at hw
  refine (MeasureTheory.measure_mono ?_).trans hw
  rintro y ⟨hy1, hy2, hy3⟩
  refine ⟨hy2, ?_⟩
  set P := ∏ i, (y - X i) with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hy2 i)
  have hPe : ∀ j, ∏ i ∈ Finset.univ.erase j, (y - X i) = P/(y - X j) := by
    intro j
    rw [eq_div_iff (sub_ne_zero.2 (hy2 j)), hP, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hterm : ∀ j, ∏ i ∈ Finset.univ.erase j, (y - X i)/(X j - X i) = P*σ j/(y - X j) := by
    intro j
    rw [Finset.prod_div_distrib, hPe, hσ]; simp only [div_eq_mul_inv]; ring
  have hL : lebesgueFunction X y = |P| * ∑ j, |σ j|/|y - X j| := by
    unfold lebesgueFunction
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [hterm, abs_div, abs_mul]; ring
  have hQy : Q.eval y = P*∑ j, Q.eval (X j)*σ j/(y - X j) := by
    have := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin n))) (v := X) (f := Q) hinj.injOn (by simpa using hQd)
    have h := congrArg (Polynomial.eval y) this
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
    have : ∀ i, Polynomial.eval y (Lagrange.basisDivisor (X j) (X i)) = (y - X i)/(X j - X i) := by
      intro i; simp [Lagrange.basisDivisor]; ring
    simp only [this]
    rw [hterm]; ring
  have hK : ∑ j, |σ j|/S*K y (X j) ≤ (∑ j, |σ j|/|y - X j|)/S := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum; intro j _
    have hp : 0 < |y - X j| := abs_pos.2 (sub_ne_zero.2 (hy2 j))
    have : K y (X j) ≤ 1/|y - X j| := by
      rw [le_div_iff₀ hp]; exact h4 _ _ (by linarith) (hX1 j)
    calc _ ≤ |σ j|/S*(1/|y - X j|) := by gcongr
      _ = _ := by ring
  have hg : ∑ j, u*(Q.eval (X j)*σ j/S)/(y - X j) = u*(Q.eval y)/(S*P) := by
    rw [hQy]
    calc _ = u/S*∑ j, Q.eval (X j)*σ j/(y - X j) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by field_simp
  rw [hg, abs_div, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hSpos, abs_of_nonneg (hQ0 y (by linarith))]
  have hPp : 0 < |P| := abs_pos.2 hP0
  rw [le_div_iff₀ (by positivity), one_mul]
  have k1 := hQ1 y hy1
  have k2 := hQ0 y (by linarith)
  rw [hL] at hy3
  set H := ∑ j, |σ j|/|y - X j| with hH
  have k3 : 1 ≤ Q.eval y*(H/S) := k1.trans (mul_le_mul_of_nonneg_left hK k2)
  have k4 : S ≤ Q.eval y*H := by
    have : Q.eval y*(H/S) = Q.eval y*H/S := by ring
    rw [this, le_div_iff₀ hSpos, one_mul] at k3; exact k3
  calc S*|P| ≤ Q.eval y*H*|P| := by gcongr
    _ = Q.eval y*(|P| * H) := by ring
    _ ≤ Q.eval y*u := by gcongr
    _ = _ := by ring

lemma lower_final (c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, IsRow X →
    2 - Real.pi*c - ε ≤ superlevelLength X (c*Real.log n) := by
  have hpi := Real.pi_pos
  set δ := min (1/2) (ε/4) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ2 : δ ≤ ε/4 := min_le_right _ _
  obtain ⟨C, hC⟩ := kernel_exists δ hδ0 hδ1
  have ev2 : Tendsto (fun n:ℕ => Real.log n - C) atTop atTop :=
    tendsto_atTop_add_const_right _ (-C) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have t1 : Tendsto (fun D:ℝ => (c+c*C+1)/D + (c*C+1)/D^2) atTop (𝓝 (0+0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  rw [add_zero] at t1
  have t2 := (t1.comp ev2).eventually (gt_mem_nhds (show 0 < ε/(2*Real.pi) by positivity))
  filter_upwards [hC, t2, ev2.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn h2 h3 h4 X hX
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := hn
  set D := Real.log n - C with hD
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set u := c*Real.log n with hu
  have hu0 : 0 ≤ u := mul_nonneg hc hlog
  have hcore := lower_core h4 X hX δ D (1/D+1/D^2) (u+1) hδ0 (by positivity) (by linarith) (by field_simp; linarith) K k1 k2 k3 k4 k5
  have hval : Real.pi*((u+1)*(1/D+1/D^2)) ≤ Real.pi*c + ε/2 := by
    have e1 : (u+1)*(1/D+1/D^2) = c + ((c+c*C+1)/D + (c*C+1)/D^2) := by
      have : Real.log n = D + C := by rw [hD]; ring
      rw [hu, this]; field_simp; ring
    rw [e1]
    simp only [Function.comp] at h2
    have : Real.pi*((c+c*C+1)/D + (c*C+1)/D^2) ≤ Real.pi*(ε/(2*Real.pi)) := by gcongr
    have e2 : Real.pi*(ε/(2*Real.pi)) = ε/2 := by field_simp
    linarith
  unfold superlevelLength
  set E := {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧ u < lebesgueFunction X x} with hE
  have hEfin : MeasureTheory.volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : MeasureTheory.volume (Set.Icc (-1:ℝ) 1) ≠ ⊤) (MeasureTheory.measure_mono fun x hx => hx.1)
  have hcov : Set.Icc (-1:ℝ) 1 ⊆ E ∪ ({y : ℝ | |y| ≤ 1-δ ∧ (∀ j, y ≠ X j) ∧ lebesgueFunction X y ≤ u+1} ∪ (Set.range X ∪ (Set.Icc (-1) (-1+δ) ∪ Set.Icc (1-δ) 1))) := by
    intro x hx
    by_cases a1 : u < lebesgueFunction X x
    · left; exact ⟨hx, a1⟩
    right
    by_cases a2 : x ∈ Set.range X
    · right; left; exact a2
    by_cases a3 : |x| ≤ 1-δ
    · left; exact ⟨a3, fun j h => a2 ⟨j, h.symm⟩, by linarith⟩
    right; right
    rcases le_total 0 x with h | h
    · right; rw [abs_of_nonneg h] at a3; exact ⟨by linarith, hx.2⟩
    · left; rw [abs_of_nonpos h] at a3; exact ⟨hx.1, by linarith⟩
  have hrange : MeasureTheory.volume (Set.range X) = 0 := (Set.finite_range X).measure_zero _
  have hm := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hcov
  have hm2 : ENNReal.ofReal 2 ≤ ENNReal.ofReal ((MeasureTheory.volume E).toReal + (Real.pi*((u+1)*(1/D+1/D^2)) + (0+(δ+δ)))) := by
    calc ENNReal.ofReal 2 = MeasureTheory.volume (Set.Icc (-1:ℝ) 1) := by rw [Real.volume_Icc]; norm_num
      _ ≤ _ := hm
      _ ≤ MeasureTheory.volume E + (ENNReal.ofReal (Real.pi*((u+1)*(1/D+1/D^2))) + (0 + (ENNReal.ofReal δ + ENNReal.ofReal δ))) := by
          refine (MeasureTheory.measure_union_le _ _).trans ?_
          gcongr
          refine (MeasureTheory.measure_union_le _ _).trans ?_
          gcongr
          refine (MeasureTheory.measure_union_le _ _).trans ?_
          rw [hrange]
          gcongr
          refine (MeasureTheory.measure_union_le _ _).trans ?_
          rw [Real.volume_Icc, Real.volume_Icc]
          apply le_of_eq; congr 2 <;> ring
      _ = _ := by
          rw [zero_add, zero_add, ← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hEfin]
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hm2
  linarith

lemma lag_poly {ι : Type} [Fintype ι] [DecidableEq ι] (Y : ι → ℝ) (hY : Function.Injective Y) (F : Polynomial ℝ) (hF : F ≠ 0)
    (hd : F.natDegree ≤ Fintype.card ι) (h0 : ∀ i, F.eval (Y i) = 0) (x : ℝ) (hx : ∀ i, x ≠ Y i) (i : ι) :
    |∏ j ∈ Finset.univ.erase i, (x - Y j)/(Y i - Y j)| = |F.eval x|/(|F.derivative.eval (Y i)| * |x - Y i|) := by
  have hdvd : Lagrange.nodal Finset.univ Y ∣ F := by
    rw [Lagrange.nodal]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C hY hab
    · intro j _; exact Polynomial.dvd_iff_isRoot.2 (h0 j)
  obtain ⟨G, hG⟩ := hdvd
  have hnm : (Lagrange.nodal Finset.univ Y).Monic := Lagrange.nodal_monic
  have hG0 : G ≠ 0 := by rintro rfl; simp at hG; exact hF hG
  have hGd : G.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hG
    rw [hnm.natDegree_mul' hG0, Lagrange.natDegree_nodal, Finset.card_univ] at this
    omega
  obtain ⟨g, rfl⟩ := Polynomial.natDegree_eq_zero.1 hGd
  have hg : g ≠ 0 := by rintro rfl; simp at hG0
  have e1 : F.derivative.eval (Y i) = (∏ j ∈ Finset.univ.erase i, (Y i - Y j)) * g := by
    rw [hG, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]
  have e2 : F.eval x = ((x - Y i) * ∏ j ∈ Finset.univ.erase i, (x - Y j)) * g := by
    rw [hG, Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_nodal, Finset.mul_prod_erase _ (fun j => x - Y j) (Finset.mem_univ i)]
  rw [e1, e2, Finset.prod_div_distrib, abs_div, abs_mul, abs_mul, abs_mul]
  have n1 : |x - Y i| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 (hx i))
  have n2 : |g| ≠ 0 := abs_ne_zero.2 hg
  have n3 : |∏ j ∈ Finset.univ.erase i, (Y i - Y j)| ≠ 0 := by
    apply abs_ne_zero.2
    rw [Finset.prod_ne_zero_iff]; intro j hj
    exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hY h).symm
  field_simp

lemma dT (n : ℕ) (θ : ℝ) : (Polynomial.Chebyshev.T ℝ n).derivative.eval (Real.cos θ) * Real.sin θ = n * Real.sin (n*θ) := by
  have h1 : HasDerivAt (fun θ:ℝ => (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ)) ((Polynomial.Chebyshev.T ℝ n).derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
    ((Polynomial.Chebyshev.T ℝ n).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have h2 : HasDerivAt (fun θ:ℝ => Real.cos (n*θ)) (-Real.sin (n*θ) * (n*1)) θ :=
    ((hasDerivAt_id' θ).const_mul (n:ℝ)).cos
  have e : (fun θ:ℝ => (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ)) = fun θ:ℝ => Real.cos (n*θ) := by
    funext θ; have := Polynomial.Chebyshev.T_real_cos θ n; simpa using this
  rw [e] at h1
  have := h1.unique h2
  linarith

lemma cot_le (x : ℝ) (h0 : 0 < x) (h1 : x ≤ Real.pi/2) : |Real.cos x|/|Real.sin x| ≤ 1/x := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  rw [abs_of_pos hs, abs_of_nonneg hc, div_le_div_iff₀ hs h0, one_mul]
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, Real.cos_pi_div_two]; simp
  · have hc' : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have := Real.le_tan h0.le h
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc'] at this
    linarith

lemma trig_bd (θ φ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi) (h2 : 0 ≤ φ) (h3 : φ ≤ Real.pi) (hne : θ ≠ φ) :
    Real.sin φ/|Real.cos θ - Real.cos φ| ≤ 1/|θ-φ| + (1/θ + 1/(Real.pi-θ)) := by
  set A := (φ-θ)/2 with hA
  set B := (φ+θ)/2 with hB
  have e1 : Real.cos θ - Real.cos φ = 2*(Real.sin A*Real.sin B) := by
    rw [Real.cos_sub_cos, show (θ+φ)/2 = B by rw [hB]; ring, show (θ-φ)/2 = -A by rw [hA]; ring, Real.sin_neg]; ring
  have e2 : Real.sin φ = Real.sin A*Real.cos B + Real.cos A*Real.sin B := by
    rw [← Real.sin_add]; congr 1; rw [hA, hB]; ring
  have hBp : 0 < B := by rw [hB]; linarith
  have hBp2 : B < Real.pi := by rw [hB]; linarith
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hBp hBp2
  have hAn : A ≠ 0 := by rw [hA]; intro h; apply hne; linarith
  have hAa : |A| = |θ-φ|/2 := by rw [hA, abs_div, abs_sub_comm]; norm_num
  have hAp : 0 < |A| := abs_pos.2 hAn
  have hAle : |A| ≤ Real.pi/2 := by rw [abs_le]; constructor <;> (rw [hA]; linarith)
  have hcA := cot_le |A| hAp hAle
  have habsA : |Real.cos (|A|)|/|Real.sin (|A|)| = |Real.cos A|/|Real.sin A| := by
    rcases abs_choice A with h | h <;> rw [h]
    rw [Real.cos_neg, Real.sin_neg, abs_neg]
  rw [habsA, hAa] at hcA
  have hsA : 0 < |Real.sin A| := by
    have : 0 < Real.sin |A| := Real.sin_pos_of_pos_of_lt_pi hAp (by linarith [Real.pi_pos])
    rcases abs_choice A with h | h
    · rw [h] at this; exact abs_pos.2 this.ne'
    · rw [h, Real.sin_neg] at this; exact abs_pos.2 (by linarith)
  have hcB : |Real.cos B|/|Real.sin B| ≤ 2*(1/θ + 1/(Real.pi-θ)) := by
    have p1 : 0 < Real.pi - θ := by linarith
    rcases le_total B (Real.pi/2) with h | h
    · refine (cot_le B hBp h).trans ?_
      have : 1/B ≤ 2*(1/θ) := by
        rw [mul_one_div, div_le_div_iff₀ hBp h0, hB]; linarith
      have : 0 < 1/(Real.pi-θ) := by positivity
      linarith
    · have := cot_le (Real.pi-B) (by linarith) (by linarith)
      rw [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg] at this
      refine this.trans ?_
      have : 1/(Real.pi-B) ≤ 2*(1/(Real.pi-θ)) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) p1, hB]; linarith
      have : 0 < 1/θ := by positivity
      linarith
  have hsB' : 0 < |Real.sin B| := abs_pos.2 hsB.ne'
  have hD : |Real.cos θ - Real.cos φ| = 2*(|Real.sin A| * |Real.sin B|) := by
    rw [e1, abs_mul, abs_mul]; norm_num
  calc _ ≤ (|Real.sin A| * |Real.cos B| + |Real.cos A| * |Real.sin B|)/(2*(|Real.sin A| * |Real.sin B|)) := by
        rw [hD]; gcongr
        rw [e2]
        refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
        rw [abs_mul, abs_mul]
    _ = (|Real.cos B|/|Real.sin B|)/2 + (|Real.cos A|/|Real.sin A|)/2 := by field_simp
    _ ≤ (2*(1/θ + 1/(Real.pi-θ)))/2 + (1/(|θ-φ|/2))/2 := by gcongr
    _ = _ := by field_simp; ring

lemma dist_sum (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) (m j0 : ℕ) (hj0 : j0 ≤ m) :
    ∑ j ∈ Finset.range m, f (if j0 ≤ j then j - j0 else j0 - j) ≤ 2*∑ l ∈ Finset.range (m+2), f l := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun j => j0 ≤ j)]
  have h1 : ∑ j ∈ (Finset.range m).filter (fun j => j0 ≤ j), f (if j0 ≤ j then j - j0 else j0 - j) ≤ ∑ l ∈ Finset.range (m+2), f l := by
    have : ∑ j ∈ (Finset.range m).filter (fun j => j0 ≤ j), f (if j0 ≤ j then j - j0 else j0 - j) = ∑ l ∈ ((Finset.range m).filter (fun j => j0 ≤ j)).image (fun j => j - j0), f l := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro j hj; rw [if_pos (Finset.mem_filter.1 hj).2]
      · intro a ha b hb hab
        have := (Finset.mem_filter.1 ha).2
        have := (Finset.mem_filter.1 hb).2
        simp only at hab; omega
    rw [this]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => hf l)
    intro l hl
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hl ⊢
    obtain ⟨j, hj, rfl⟩ := hl; omega
  have h2 : ∑ j ∈ (Finset.range m).filter (fun j => ¬ j0 ≤ j), f (if j0 ≤ j then j - j0 else j0 - j) ≤ ∑ l ∈ Finset.range (m+2), f l := by
    have : ∑ j ∈ (Finset.range m).filter (fun j => ¬ j0 ≤ j), f (if j0 ≤ j then j - j0 else j0 - j) = ∑ l ∈ ((Finset.range m).filter (fun j => ¬ j0 ≤ j)).image (fun j => j0 - j), f l := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro j hj; rw [if_neg (Finset.mem_filter.1 hj).2]
      · intro a ha b hb hab
        have := (Finset.mem_filter.1 ha).2
        have := (Finset.mem_filter.1 hb).2
        simp only at hab; omega
    rw [this]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => hf l)
    intro l hl
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hl ⊢
    obtain ⟨j, hj, rfl⟩ := hl; omega
  linarith

lemma harm_sum (m : ℕ) (a b : ℝ) : ∑ l ∈ Finset.range (m+2), (if l ≤ 1 then b else a/((l:ℝ)-1)) = 2*b + a*(harmonic m : ℝ) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [harmonic]
  push_cast
  rw [Finset.mul_sum]
  have h : ∀ l ∈ Finset.range m, (if l+1+1 ≤ 1 then b else a/((l:ℝ)+1+1-1)) = a*((l:ℝ)+1)⁻¹ := by
    intro l _; rw [if_neg (by omega), add_sub_cancel_right, div_eq_mul_inv]
  have h' := Finset.sum_congr (rfl : Finset.range m = Finset.range m) h
  simp at h' ⊢
  rw [h']; ring

lemma riemann (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 0 < k ∧
    ∑ i ∈ Finset.range k, (1/(k:ℝ))*(s*Real.sin ((2*(i:ℝ)+1)*Real.pi/(2*k))/Real.sqrt (1-(s*Real.cos ((2*(i:ℝ)+1)*Real.pi/(2*k)))^2)) ≤ 2/Real.pi*Real.arcsin s + ε := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun v => s*Real.sin v/Real.sqrt (1-(s*Real.cos v)^2) with hg
  set G : ℝ → ℝ := fun v => -Real.arcsin (s*Real.cos v) with hG
  have hlt : ∀ v, |s*Real.cos v| < 1 := by
    intro v; rw [abs_mul, abs_of_pos hs0]
    nlinarith [Real.abs_cos_le_one v, abs_nonneg (Real.cos v)]
  have hpos : ∀ v, 0 < 1-(s*Real.cos v)^2 := by
    intro v; have := (sq_lt_one_iff_abs_lt_one _).2 (hlt v); linarith
  have hgc : Continuous g := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro v; exact (Real.sqrt_pos.2 (hpos v)).ne'
  have hGd : ∀ v, HasDerivAt G (g v) v := by
    intro v
    have h1 := (abs_lt.1 (hlt v))
    have := ((Real.hasDerivAt_arcsin h1.1.ne' h1.2.ne).comp v ((Real.hasDerivAt_cos v).const_mul s)).neg
    refine this.congr_deriv ?_
    simp only [hg]; ring
  have huc := (isCompact_Icc (a := (0:ℝ)) (b := Real.pi)).uniformContinuousOn_of_continuous hgc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨d, hd, hd2⟩ := huc ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi/d)
  have hkr : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hkr
  refine ⟨k, hk0, ?_⟩
  set h := Real.pi/k with hh
  have hh0 : 0 < h := by positivity
  have hhd : h < d := by rw [hh, div_lt_iff₀ hkr]; rw [div_lt_iff₀ hd] at hk; linarith
  have key : ∀ i ∈ Finset.range k, (1/(k:ℝ))*g ((2*(i:ℝ)+1)*Real.pi/(2*k)) ≤ 1/Real.pi*(G (((i+1:ℕ):ℝ)*h) - G ((i:ℝ)*h)) + ε/k := by
    intro i hi
    have hik : ((i:ℝ)+1) ≤ k := by exact_mod_cast Finset.mem_range.1 hi
    have hi0 : (0:ℝ) ≤ i := by positivity
    have hkh : (k:ℝ)*h = Real.pi := by rw [hh]; field_simp
    obtain ⟨c, hc, hc2⟩ := exists_hasDerivAt_eq_slope G g (show (i:ℝ)*h < ((i+1:ℕ):ℝ)*h by push_cast; nlinarith)
      (fun v _ => (hGd v).continuousAt.continuousWithinAt) (fun v _ => hGd v)
    push_cast at hc hc2 ⊢
    have hv : (2*(i:ℝ)+1)*Real.pi/(2*k) = (i:ℝ)*h + h/2 := by rw [hh]; field_simp; try ring
    rw [hv]
    have hub : ((i:ℝ)+1)*h ≤ Real.pi := by rw [← hkh]; gcongr
    have h3 := hd2 ((i:ℝ)*h+h/2) ⟨by positivity, by nlinarith⟩ c ⟨by nlinarith [hc.1, mul_nonneg hi0 hh0.le], by linarith [hc.2]⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith [hc.1, hc.2])
    rw [Real.dist_eq] at h3
    have h4 := (abs_lt.1 h3).2
    have h5 : G (((i:ℝ)+1)*h) - G ((i:ℝ)*h) = g c*h := by
      rw [hc2]; field_simp; try ring
    rw [h5]
    calc 1/(k:ℝ)*g ((i:ℝ)*h+h/2) ≤ 1/(k:ℝ)*(g c+ε) := by gcongr; linarith
      _ = _ := by rw [hh]; field_simp
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun i:ℕ => G ((i:ℝ)*h))]
  have e1 : (k:ℝ)*h = Real.pi := by rw [hh]; field_simp
  have e2 : G Real.pi = Real.arcsin s := by simp [hG, Real.arcsin_neg]
  have e3 : G 0 = -Real.arcsin s := by simp [hG]
  rw [e1, e2, Nat.cast_zero, zero_mul, e3]
  apply le_of_eq
  simp; field_simp; ring

lemma sin_sum_le (m : ℕ) (hm : 0 < m) : ∑ j ∈ Finset.range m, Real.sin ((j:ℝ)*(Real.pi/m)) ≤ 2*m/Real.pi := by
  have hpi := Real.pi_pos
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  set h := Real.pi/m with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ Real.pi := div_le_self hpi.le hmr
  have hs : 0 < Real.sin (h/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have tel : ∀ k : ℕ, 2*Real.sin (h/2)*∑ j ∈ Finset.range k, Real.sin ((j:ℝ)*h) = Real.cos (h/2) - Real.cos ((k:ℝ)*h - h/2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [show ((k:ℝ)+1)*h - h/2 = (k:ℝ)*h + h/2 by ring, Real.cos_add, Real.cos_sub]; ring
  have t := tel m
  have e : (m:ℝ)*h = Real.pi := by rw [hh]; field_simp
  rw [e, Real.cos_pi_sub] at t
  have c1 := cot_le (h/2) (by linarith) (by linarith)
  have hc : 0 ≤ Real.cos (h/2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  rw [abs_of_nonneg hc, abs_of_pos hs] at c1
  have e2 : ∑ j ∈ Finset.range m, Real.sin ((j:ℝ)*h) = Real.cos (h/2)/Real.sin (h/2) := by
    rw [eq_div_iff hs.ne']; linarith
  rw [e2]
  refine c1.trans (le_of_eq ?_)
  rw [hh]; field_simp

set_option maxHeartbeats 2000000 in
lemma cheb_meas (p δ : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∀ᶠ m : ℕ in atTop,
    MeasureTheory.volume {y : ℝ | |y| ≤ 1-δ ∧ Real.sin (Real.pi*p/2) < |(Polynomial.Chebyshev.T ℝ m).eval y|} ≤ ENNReal.ofReal (2*(1-p)) := by
  have hpi := Real.pi_pos
  set θ0 := Real.arccos (1-δ) with hθ0
  have hθ0p : 0 < θ0 := Real.arccos_pos.2 (by linarith)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.pi/θ0), eventually_gt_atTop 0] with m hm1 hm
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hθ0p] at hm1
  set ρ := Real.pi/2 - Real.pi*p/2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; nlinarith
  have hρ1 : ρ < Real.pi/2 := by rw [hρ]; have : 0 < Real.pi*p/2 := by positivity
                                 linarith
  set r := ρ/m with hr
  have hr0 : 0 < r := by positivity
  have hmr2 : (m:ℝ)*r = ρ := by rw [hr]; field_simp
  set t : ℕ → ℝ := fun j => (j:ℝ)*(Real.pi/m) with ht
  have hmt : ∀ j, (m:ℝ)*t j = j*Real.pi := by intro j; simp only [ht]; field_simp
  have hsub : {y : ℝ | |y| ≤ 1-δ ∧ Real.sin (Real.pi*p/2) < |(Polynomial.Chebyshev.T ℝ m).eval y|} ⊆ ⋃ j ∈ Finset.range m, Set.Icc (Real.cos (t j + r)) (Real.cos (t j - r)) := by
    rintro y ⟨hy1, hy2⟩
    have hy := abs_le.1 hy1
    set θ := Real.arccos y with hθ
    have hcos : Real.cos θ = y := Real.cos_arccos (by linarith) (by linarith)
    have hθ1 : θ0 ≤ θ := Real.arccos_le_arccos hy.2
    have hθ2 : θ ≤ Real.pi - θ0 := by
      rw [hθ0, ← Real.arccos_neg]; exact Real.arccos_le_arccos (by linarith)
    have hT : (Polynomial.Chebyshev.T ℝ m).eval y = Real.cos (m*θ) := by
      rw [← hcos]; have := Polynomial.Chebyshev.T_real_cos θ m; simpa using this
    rw [hT] at hy2
    set J := round ((m:ℝ)*θ/Real.pi) with hJ
    have hJ1 : |(m:ℝ)*θ/Real.pi - J| ≤ 1/2 := abs_sub_round _
    have hJ2 : |(m:ℝ)*θ - J*Real.pi| ≤ Real.pi/2 := by
      have : (m:ℝ)*θ - J*Real.pi = ((m:ℝ)*θ/Real.pi - J)*Real.pi := by field_simp
      rw [this, abs_mul, abs_of_pos hpi]; nlinarith
    have hcc : |Real.cos (m*θ)| = Real.cos |(m:ℝ)*θ - J*Real.pi| := by
      rw [Real.cos_abs]
      have h1 : 0 ≤ Real.cos ((m:ℝ)*θ - J*Real.pi) := Real.cos_nonneg_of_mem_Icc (abs_le.1 hJ2 |> fun h => ⟨by linarith [h.1], h.2⟩)
      rw [← abs_of_nonneg h1, Real.cos_sub_int_mul_pi, abs_mul]
      have : |((-1:ℝ))^J| = 1 := by rw [abs_zpow]; simp
      rw [this, one_mul]
    have hlt : |(m:ℝ)*θ - J*Real.pi| < ρ := by
      by_contra hcon
      push Not at hcon
      have := Real.cos_le_cos_of_nonneg_of_le_pi hρ0.le (by linarith) hcon
      have e : Real.cos ρ = Real.sin (Real.pi*p/2) := by rw [hρ, Real.cos_pi_div_two_sub]
      rw [hcc] at hy2; linarith
    have hl := abs_lt.1 hlt
    have b1 : Real.pi ≤ m*θ := by nlinarith
    have b2 : (m:ℝ)*θ ≤ m*Real.pi - Real.pi := by nlinarith
    have hJpos : (0:ℝ) < J := by
      have : 0 < (J:ℝ)*Real.pi := by linarith
      exact (mul_pos_iff_of_pos_right hpi).1 this
    have hJlt : (J:ℝ) < m := by
      have : (J:ℝ)*Real.pi < m*Real.pi := by linarith
      exact (mul_lt_mul_iff_left₀ hpi).1 this
    have hJ0 : 0 < J := by exact_mod_cast hJpos
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hJ0.le
    rw [hj] at hJlt hJ0 hl
    push_cast at hJlt hl
    have hjm : j < m := by exact_mod_cast hJlt
    have hj1 : 1 ≤ j := by omega
    have hj1r : (1:ℝ) ≤ j := by exact_mod_cast hj1
    have hjmr : (j:ℝ)+1 ≤ m := by exact_mod_cast hjm
    simp only [Set.mem_iUnion]
    refine ⟨j, Finset.mem_range.2 hjm, ?_⟩
    have c1 : t j - r ≤ θ := by
      have : (m:ℝ)*(t j - r) ≤ m*θ := by rw [mul_sub, hmt, hmr2]; linarith
      exact le_of_mul_le_mul_left this hmr
    have c2 : θ ≤ t j + r := by
      have : (m:ℝ)*θ ≤ m*(t j + r) := by rw [mul_add, hmt, hmr2]; linarith
      exact le_of_mul_le_mul_left this hmr
    have c3 : 0 ≤ t j - r := by
      have : (m:ℝ)*0 ≤ m*(t j - r) := by rw [mul_sub, hmt, hmr2]; nlinarith
      exact le_of_mul_le_mul_left this hmr
    have c4 : t j + r ≤ Real.pi := by
      have : (m:ℝ)*(t j + r) ≤ m*Real.pi := by rw [mul_add, hmt, hmr2]; nlinarith
      exact le_of_mul_le_mul_left this hmr
    rw [← hcos]
    exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) c4 c2, Real.cos_le_cos_of_nonneg_of_le_pi c3 (by linarith) c1⟩
  refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_biUnion_finset_le _ _).trans ?_)
  have hsin : ∀ j ∈ Finset.range m, 0 ≤ Real.sin (t j) := by
    intro j hj
    have hjm : (j:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hj).le
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by simp only [ht]; positivity)
    have : (m:ℝ)*t j ≤ m*Real.pi := by rw [hmt]; gcongr
    exact le_of_mul_le_mul_left this hmr
  calc _ ≤ ∑ j ∈ Finset.range m, ENNReal.ofReal (2*r*Real.sin (t j)) := by
        apply Finset.sum_le_sum; intro j hj
        rw [Real.volume_Icc]
        apply ENNReal.ofReal_le_ofReal
        have e : Real.cos (t j - r) - Real.cos (t j + r) = 2*Real.sin (t j)*Real.sin r := by rw [Real.cos_sub, Real.cos_add]; ring
        rw [e]
        have := Real.sin_le hr0.le
        have := hsin j hj
        nlinarith
    _ = ENNReal.ofReal (∑ j ∈ Finset.range m, 2*r*Real.sin (t j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]; intro j hj; exact mul_nonneg (by positivity) (hsin j hj)
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        calc _ ≤ 2*r*(2*m/Real.pi) := by gcongr; exact sin_sum_le m hm
          _ = 4*(m*r)/Real.pi := by ring
          _ = _ := by rw [hmr2, hρ]; field_simp; ring

noncomputable def ang (m : ℕ) (y0 : ℝ) (j : ℕ) : ℝ := ((j:ℝ)*Real.pi + Real.arccos ((-1)^j*y0))/m

lemma ang_facts (m : ℕ) (hm : 0 < m) (y0 : ℝ) (hy : |y0| < 1) (j : ℕ) :
    (j:ℝ)*Real.pi/m < ang m y0 j ∧ ang m y0 j < ((j:ℝ)+1)*Real.pi/m ∧ Real.cos (m*ang m y0 j) = y0 := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have habs : |(-1:ℝ)^j*y0| < 1 := by rw [abs_mul, abs_pow]; simpa using hy
  have h1 := abs_lt.1 habs
  have a1 : 0 < Real.arccos ((-1)^j*y0) := Real.arccos_pos.2 h1.2
  have a2 : Real.arccos ((-1)^j*y0) < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
    have := Real.arccos_eq_pi.1 h; linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold ang; gcongr; linarith
  · unfold ang; gcongr; linarith
  · unfold ang
    rw [mul_div_cancel₀ _ hmr.ne', add_comm, Real.cos_add_nat_mul_pi, Real.cos_arccos h1.1.le h1.2.le, ← mul_assoc, ← mul_pow]; simp

lemma node_sum (m : ℕ) (hm : 0 < m) (θ y0 Pv Lk : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi) (hy : |y0| < 1) (hP0 : 0 ≤ Pv) (hP1 : Pv ≤ 1)
    (hLk : 0 ≤ Lk) (hP2 : Pv ≤ Lk * |Real.cos (m*θ) - y0|) (hne : ∀ j < m, θ ≠ ang m y0 j) :
    ∑ j ∈ Finset.range m, Pv*(Real.sin (ang m y0 j)/(m * |Real.cos θ - Real.cos (ang m y0 j)|)) ≤
      2/Real.pi*(1+Real.log m) + 4*(Lk*(1+Real.pi*(1/θ+1/(Real.pi-θ)))) + (1/θ+1/(Real.pi-θ)) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hpt : 0 < Real.pi - θ := by linarith
  set Cθ := 1/θ+1/(Real.pi-θ) with hCθ
  have hC0 : 0 < Cθ := by positivity
  set B := Lk*(1+Real.pi*Cθ) with hB
  have hB0 : 0 ≤ B := by positivity
  set j0 := ⌊(m:ℝ)*θ/Real.pi⌋₊ with hj0
  have hj1 : (j0:ℝ) ≤ (m:ℝ)*θ/Real.pi := Nat.floor_le (by positivity)
  have hj2 : (m:ℝ)*θ/Real.pi < j0+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hpi] at hj1
  rw [div_lt_iff₀ hpi] at hj2
  have hj0m : j0 ≤ m := by
    have : (j0:ℝ)*Real.pi < m*Real.pi := lt_of_le_of_lt hj1 (by gcongr)
    exact_mod_cast ((mul_lt_mul_iff_left₀ hpi).1 this).le
  set f : ℕ → ℝ := fun l => if l ≤ 1 then B else (1/Real.pi)/((l:ℝ)-1) with hf
  have hf0 : ∀ l, 0 ≤ f l := by
    intro l; simp only [hf]; split_ifs with h
    · exact hB0
    · have : (1:ℝ) < l := by exact_mod_cast (not_le.1 h)
      have : (0:ℝ) < l-1 := by linarith
      positivity
  have key : ∀ j ∈ Finset.range m, Pv*(Real.sin (ang m y0 j)/(m * |Real.cos θ - Real.cos (ang m y0 j)|)) ≤ f (if j0 ≤ j then j - j0 else j0 - j) + Cθ/m := by
    intro j hj
    have hjm : (j:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.1 hj
    obtain ⟨a1, a2, a3⟩ := ang_facts m hm y0 hy j
    set φ := ang m y0 j with hφ
    have hφ0 : 0 ≤ φ := le_trans (by positivity) a1.le
    have hφ1 : φ ≤ Real.pi := by
      refine a2.le.trans ?_
      rw [div_le_iff₀ hmr]; nlinarith
    rw [div_lt_iff₀ hmr] at a1
    rw [lt_div_iff₀ hmr] at a2
    have hneq := hne j (Finset.mem_range.1 hj)
    have hd : 0 < |θ-φ| := abs_pos.2 (sub_ne_zero.2 hneq)
    have hb := trig_bd θ φ h0 h1 hφ0 hφ1 hneq
    have hb0 : 0 ≤ Real.sin φ/|Real.cos θ - Real.cos φ| := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφ1) (abs_nonneg _)
    have e1 : Pv*(Real.sin φ/(m * |Real.cos θ - Real.cos φ|)) = Pv*(Real.sin φ/|Real.cos θ - Real.cos φ|)/m := by
      rw [mul_div_assoc, div_div, mul_comm (m:ℝ)]
    rw [e1]
    have hnear : Pv*(Real.sin φ/|Real.cos θ - Real.cos φ|)/m ≤ B := by
      have hl : |Real.cos (m*θ) - y0| ≤ m * |θ-φ| := by
        rw [← a3]
        refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
        rw [← mul_sub, abs_mul, abs_of_pos hmr]
      have hdpi : |θ-φ| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
      rw [div_le_iff₀ hmr]
      calc _ ≤ (Lk*(m * |θ-φ|))*(1/|θ-φ| + Cθ) := by
            apply mul_le_mul (hP2.trans (by gcongr)) hb hb0 (by positivity)
        _ = Lk*(1+|θ-φ| * Cθ)*m := by field_simp
        _ ≤ _ := by rw [hB]; gcongr
    have hfar : ∀ l : ℕ, 1 < l → ((l:ℝ)-1)*Real.pi ≤ m * |θ-φ| → Pv*(Real.sin φ/|Real.cos θ - Real.cos φ|)/m ≤ (1/Real.pi)/((l:ℝ)-1) + Cθ/m := by
      intro l hl hd2
      have hl' : (0:ℝ) < l-1 := by have : (1:ℝ) < l := by exact_mod_cast hl
                                   linarith
      calc _ ≤ 1*(1/|θ-φ| + Cθ)/m := by gcongr
        _ = 1/(m * |θ-φ|) + Cθ/m := by field_simp
        _ ≤ 1/(((l:ℝ)-1)*Real.pi) + Cθ/m := by gcongr
        _ = _ := by field_simp
    have hCm : 0 ≤ Cθ/m := by positivity
    by_cases hc : j0 ≤ j
    · rw [if_pos hc]
      simp only [hf]
      split_ifs with h
      · linarith
      · apply hfar _ (by omega)
        rw [Nat.cast_sub hc]
        have : (m:ℝ)*(φ-θ) ≤ m * |θ-φ| := by rw [abs_sub_comm]; gcongr; exact le_abs_self _
        nlinarith
    · rw [if_neg hc]
      simp only [hf]
      split_ifs with h
      · linarith
      · apply hfar _ (by omega)
        rw [Nat.cast_sub (by omega)]
        have : (m:ℝ)*(θ-φ) ≤ m * |θ-φ| := by gcongr; exact le_abs_self _
        nlinarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib]
  have s1 := dist_sum f hf0 m j0 hj0m
  have s2 : ∑ l ∈ Finset.range (m+2), f l = 2*B + (1/Real.pi)*(harmonic m : ℝ) := harm_sum m (1/Real.pi) B
  have s3 := harmonic_le_one_add_log m
  have s4 : ∑ j ∈ Finset.range m, Cθ/m = Cθ := by simp; field_simp
  rw [s4]
  have s5 : (1/Real.pi)*(harmonic m : ℝ) ≤ (1/Real.pi)*(1+Real.log m) := by gcongr
  have s6 : 2/Real.pi*(1+Real.log m) = 2*((1/Real.pi)*(1+Real.log m)) := by ring
  rw [s6]; linarith

noncomputable def vv (k i : ℕ) : ℝ := (2*(i:ℝ)+1)*Real.pi/(2*k)

lemma vv_facts (k i : ℕ) (hi : i < k) : 0 < vv k i ∧ vv k i < Real.pi ∧ Real.cos (k*vv k i) = 0 := by
  have hpi := Real.pi_pos
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hik : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
  refine ⟨by unfold vv; positivity, ?_, ?_⟩
  · unfold vv; rw [div_lt_iff₀ (by positivity)]; nlinarith
  · have : (k:ℝ)*vv k i = Real.pi/2 + i*Real.pi := by unfold vv; field_simp; ring
    rw [this, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]

noncomputable def yy (s : ℝ) (k i : ℕ) : ℝ := s*Real.cos (vv k i)

lemma yy_lt (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (k i : ℕ) : |yy s k i| < 1 := by
  unfold yy; rw [abs_mul, abs_of_pos hs0]
  nlinarith [Real.abs_cos_le_one (vv k i), abs_nonneg (Real.cos (vv k i))]

noncomputable def zz (η : ℝ) (k l : ℕ) : ℝ := 1+η+η*l/k

noncomputable def YY (m k r : ℕ) (s η : ℝ) : (Fin m × Fin k) ⊕ Fin r → ℝ :=
  Sum.elim (fun q => Real.cos (ang m (yy s k q.2) q.1)) (fun l => zz η k l)

lemma ang_mem (m : ℕ) (hm : 0 < m) (y0 : ℝ) (hy : |y0| < 1) (j : ℕ) (hj : j < m) : 0 < ang m y0 j ∧ ang m y0 j < Real.pi := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  obtain ⟨a1, a2, a3⟩ := ang_facts m hm y0 hy j
  have hjm : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  refine ⟨lt_of_le_of_lt (by positivity) a1, a2.trans_le ?_⟩
  rw [div_le_iff₀ hmr]; nlinarith

lemma YY_inj (m k r : ℕ) (hm : 0 < m) (s η : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hη : 0 < η) (hr : r < k) : Function.Injective (YY m k r s η) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hz : ∀ l : Fin r, 1 < zz η k l := by
    intro l; unfold zz
    have : 0 ≤ η*(l:ℕ)/k := by positivity
    linarith
  rintro (⟨j, i⟩ | l) (⟨j', i'⟩ | l') h
  · simp only [YY, Sum.elim_inl] at h
    obtain ⟨b1, b2⟩ := ang_mem m hm _ (yy_lt s hs0 hs1 k i) j j.2
    obtain ⟨b3, b4⟩ := ang_mem m hm _ (yy_lt s hs0 hs1 k i') j' j'.2
    have ha := Real.injOn_cos ⟨b1.le, b2.le⟩ ⟨b3.le, b4.le⟩ h
    obtain ⟨a1, a2, a3⟩ := ang_facts m hm _ (yy_lt s hs0 hs1 k i) j
    obtain ⟨a4, a5, a6⟩ := ang_facts m hm _ (yy_lt s hs0 hs1 k i') j'
    have hy : yy s k i = yy s k i' := by rw [← a3, ← a6, ha]
    rw [ha] at a1 a2
    have h1 := a1.trans a5
    have h2 := a4.trans a2
    rw [div_lt_div_iff_of_pos_right hmr, mul_lt_mul_iff_left₀ hpi] at h1 h2
    have h1' : (j:ℕ) < (j':ℕ)+1 := by exact_mod_cast h1
    have h2' : (j':ℕ) < (j:ℕ)+1 := by exact_mod_cast h2
    have hj : j = j' := Fin.ext (by omega)
    have hc : Real.cos (vv k i) = Real.cos (vv k i') := mul_left_cancel₀ hs0.ne' hy
    obtain ⟨c1, c2, _⟩ := vv_facts k i i.2
    obtain ⟨c3, c4, _⟩ := vv_facts k i' i'.2
    have hv := Real.injOn_cos ⟨c1.le, c2.le⟩ ⟨c3.le, c4.le⟩ hc
    have hi : i = i' := by
      unfold vv at hv
      rw [div_left_inj' (by positivity)] at hv
      have := mul_right_cancel₀ hpi.ne' hv
      have : ((i:ℕ):ℝ) = ((i':ℕ):ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast this)
    rw [hj, hi]
  · simp only [YY, Sum.elim_inl, Sum.elim_inr] at h
    have := hz l'; rw [← h] at this; linarith [Real.cos_le_one (ang m (yy s k i) j)]
  · simp only [YY, Sum.elim_inl, Sum.elim_inr] at h
    have := hz l; rw [h] at this; linarith [Real.cos_le_one (ang m (yy s k i') j')]
  · simp only [YY, Sum.elim_inr, zz] at h
    have : η*(l:ℕ)/k = η*(l':ℕ)/k := by linarith
    rw [div_left_inj' hk.ne'] at this
    have := mul_left_cancel₀ hη.ne' this
    congr 1; exact Fin.ext (by exact_mod_cast this)

noncomputable def PP (m k : ℕ) (s : ℝ) : Polynomial ℝ := (Polynomial.Chebyshev.T ℝ k).comp (Polynomial.C s⁻¹ * Polynomial.Chebyshev.T ℝ m)
noncomputable def RR (k r : ℕ) (η : ℝ) : Polynomial ℝ := Lagrange.nodal (Finset.univ : Finset (Fin r)) (fun l => zz η k l)

lemma T_cos (m : ℕ) (θ : ℝ) : (Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) = Real.cos (m*θ) := by
  have := Polynomial.Chebyshev.T_real_cos θ m; simpa using this

lemma PP_eval (m k : ℕ) (s x : ℝ) : (PP m k s).eval x = (Polynomial.Chebyshev.T ℝ k).eval (s⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval x) := by
  simp [PP]

lemma PP_node (m k : ℕ) (hm : 0 < m) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (i j : ℕ) (hi : i < k) (hj : j < m) :
    (PP m k s).eval (Real.cos (ang m (yy s k i) j)) = 0 ∧
    |(PP m k s).derivative.eval (Real.cos (ang m (yy s k i) j))| * ((1/(k:ℝ))*(s*Real.sin (vv k i)/Real.sqrt (1-(yy s k i)^2)) * Real.sin (ang m (yy s k i) j)) = m := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨a1, a2, a3⟩ := ang_facts m hm _ (yy_lt s hs0 hs1 k i) j
  obtain ⟨b1, b2⟩ := ang_mem m hm _ (yy_lt s hs0 hs1 k i) j hj
  obtain ⟨c1, c2, c3⟩ := vv_facts k i hi
  have hyl := yy_lt s hs0 hs1 k i
  set y := yy s k i with hy
  set φ := ang m y j with hφ
  have e1 : s⁻¹ * y = Real.cos (vv k i) := by rw [hy]; unfold yy; field_simp
  have e2 : s⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval (Real.cos φ) = Real.cos (vv k i) := by rw [T_cos, a3, e1]
  constructor
  · rw [PP_eval, e2, T_cos, c3]
  · have hsφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi b1 b2
    have hsv : 0 < Real.sin (vv k i) := Real.sin_pos_of_pos_of_lt_pi c1 c2
    have hsq : 0 < Real.sqrt (1-y^2) := Real.sqrt_pos.2 (by have := (sq_lt_one_iff_abs_lt_one _).2 hyl; linarith)
    have d1 := congrArg abs (dT m φ)
    have d2 := congrArg abs (dT k (vv k i))
    rw [abs_mul, abs_mul, Real.abs_sin_eq_sqrt_one_sub_cos_sq (m*φ), a3, abs_of_pos hsφ, abs_of_pos hmr] at d1
    rw [abs_mul, abs_mul, Real.abs_sin_eq_sqrt_one_sub_cos_sq (k*vv k i), c3, abs_of_pos hsv, abs_of_pos hk] at d2
    have hd : (PP m k s).derivative.eval (Real.cos φ) = s⁻¹*(Polynomial.Chebyshev.T ℝ m).derivative.eval (Real.cos φ) * (Polynomial.Chebyshev.T ℝ k).derivative.eval (Real.cos (vv k i)) := by
      rw [PP, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.derivative_C_mul]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [e2]
    rw [hd, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hs0)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, mul_one] at d2
    calc _ = s⁻¹*s*(1/k)*(|(Polynomial.Chebyshev.T ℝ m).derivative.eval (Real.cos φ)| * Real.sin φ)*(|(Polynomial.Chebyshev.T ℝ k).derivative.eval (Real.cos (vv k i))| * Real.sin (vv k i))/Real.sqrt (1-y^2) := by ring
      _ = _ := by rw [d1, d2]; field_simp

lemma PP_big (m k : ℕ) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (z : ℝ) (hz : 1 ≤ z) : 1 ≤ (PP m k s).eval z := by
  rw [PP_eval]
  have h1 := Polynomial.Chebyshev.one_le_eval_T_real (m:ℤ) hz
  have h2 : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).2 hs1.le
  exact Polynomial.Chebyshev.one_le_eval_T_real (k:ℤ) (by nlinarith)

lemma poly_lip (Q : Polynomial ℝ) (M : ℝ) : ∃ L, 0 ≤ L ∧ ∀ a b, |a| ≤ M → |b| ≤ M → |Q.eval a - Q.eval b| ≤ L * |a-b| := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn (f := fun x => Q.derivative.eval x) (Polynomial.continuous _).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun a b ha hb => ?_⟩
  have := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => Q.eval x) (f' := fun x => Q.derivative.eval x) (C := max L 0)
    (fun x _ => (Q.hasDerivAt x).hasDerivWithinAt) (fun x hx => (hL x hx).trans (le_max_left _ _)) (abs_le.1 hb) (abs_le.1 ha)
  simpa [Real.norm_eq_abs] using this

lemma zz_facts (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1/2) (k l : ℕ) (hl : l < k) : 1+η ≤ zz η k l ∧ zz η k l < 1+2*η := by
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlk : (l:ℝ) < k := by exact_mod_cast hl
  unfold zz
  constructor
  · have : 0 ≤ η*(l:ℕ)/k := by positivity
    linarith
  · have : η*(l:ℝ)/k < η := by rw [div_lt_iff₀ hk]; gcongr
    linarith

lemma FF_facts (m k r : ℕ) (hm : 0 < m) (s η : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hη : 0 < η) (hη1 : η ≤ 1/2) (hr : r < k) :
    PP m k s * RR k r η ≠ 0 ∧ (PP m k s * RR k r η).natDegree ≤ Fintype.card ((Fin m × Fin k) ⊕ Fin r) ∧
    ∀ i, (PP m k s * RR k r η).eval (YY m k r s η i) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval (1+2*η)) h
    rw [Polynomial.eval_mul, Polynomial.eval_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have := PP_big m k s hs0 hs1 (1+2*η) (by linarith); linarith
    · rw [RR, Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at h1
      obtain ⟨l, _, hl⟩ := h1
      have := (zz_facts η hη hη1 k l (l.2.trans hr)).2
      linarith
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (PP m k s).natDegree ≤ k*m := by
      rw [PP, Polynomial.natDegree_comp]
      have a1 : (Polynomial.Chebyshev.T ℝ k).natDegree = k := by rw [Polynomial.Chebyshev.natDegree_T]; simp
      have a2 : (Polynomial.C s⁻¹ * Polynomial.Chebyshev.T ℝ m).natDegree ≤ m := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.Chebyshev.natDegree_T]; simp
      rw [a1]; gcongr
    have h2 : (RR k r η).natDegree = r := by rw [RR, Lagrange.natDegree_nodal]; simp
    rw [h2]; simp; linarith [mul_comm k m]
  · rintro (⟨j, i⟩ | l)
    · rw [Polynomial.eval_mul]
      have := (PP_node m k hm s hs0 hs1 i j i.2 j.2).1
      simp only [YY, Sum.elim_inl]; rw [this, zero_mul]
    · rw [Polynomial.eval_mul]
      have : (RR k r η).eval (zz η k l) = 0 := by
        rw [RR, Lagrange.eval_nodal]; exact Finset.prod_eq_zero (Finset.mem_univ l) (sub_self _)
      simp only [YY, Sum.elim_inr]; rw [this, mul_zero]

lemma RR_facts (k r : ℕ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1/2) (hr : r < k) : ∃ CR Cz : ℝ, 0 ≤ CR ∧ 0 ≤ Cz ∧
    (∀ b, |b| ≤ 1 → 0 < |(RR k r η).eval b|) ∧
    (∀ a b, |a| ≤ 1 → |b| ≤ 1 → |(RR k r η).eval a| ≤ |(RR k r η).eval b| * (1 + CR * |a-b|)) ∧
    (∀ (l : Fin r) (a : ℝ), |a| ≤ 1 → |(RR k r η).eval a|/(|(RR k r η).derivative.eval (zz η k l)| * |a - zz η k l|) ≤ Cz) := by
  have hz : ∀ l : Fin r, 1+η ≤ zz η k l := fun l => (zz_facts η hη hη1 k l (l.2.trans hr)).1
  have hdist : ∀ (b : ℝ) (l : Fin r), |b| ≤ 1 → η ≤ |b - zz η k l| := by
    intro b l hb
    rw [abs_sub_comm]
    exact le_trans (by linarith [hz l, (abs_le.1 hb).2]) (le_abs_self _)
  have hlow : ∀ b, |b| ≤ 1 → η^r ≤ |(RR k r η).eval b| := by
    intro b hb
    rw [RR, Lagrange.eval_nodal, Finset.abs_prod]
    calc η^r = ∏ _l : Fin r, η := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hη.le) (fun l _ => hdist b l hb)
  have hηr : 0 < η^r := by positivity
  obtain ⟨L, hL0, hL⟩ := poly_lip (RR k r η) 1
  have hM : ∀ a, |a| ≤ 1 → |(RR k r η).eval a| ≤ |(RR k r η).eval 0| + L := by
    intro a ha
    have h1 := hL a 0 ha (by simp)
    rw [sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub ((RR k r η).eval a) ((RR k r η).eval 0)
    nlinarith
  set M := |(RR k r η).eval 0| + L with hMd
  have hM0 : 0 ≤ M := by positivity
  have hd : ∀ l : Fin r, 0 < |(RR k r η).derivative.eval (zz η k l)| := by
    intro l
    apply abs_pos.2
    rw [RR, Lagrange.eval_nodal_derivative_eval_node_eq (v := fun l : Fin r => zz η k l) (Finset.mem_univ l), Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    intro j hj h
    have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h' : zz η k l = zz η k j := sub_eq_zero.1 h
    unfold zz at h'
    have : η*(l:ℕ)/k = η*(j:ℕ)/k := by linarith
    rw [div_left_inj' hk.ne'] at this
    have := mul_left_cancel₀ hη.ne' this
    exact (Finset.ne_of_mem_erase hj) (Fin.ext (by exact_mod_cast this.symm))
  refine ⟨L/η^r, ∑ l : Fin r, M/(|(RR k r η).derivative.eval (zz η k l)| * η), by positivity, Finset.sum_nonneg fun l _ => by positivity,
    fun b hb => hηr.trans_le (hlow b hb), ?_, ?_⟩
  · intro a b ha hb
    have h1 := hL a b ha hb
    have h2 := abs_sub_abs_le_abs_sub ((RR k r η).eval a) ((RR k r η).eval b)
    have h3 := hlow b hb
    have h4 : L * |a-b| ≤ |(RR k r η).eval b| * (L/η^r * |a-b|) := by
      calc L * |a-b| = η^r * (L/η^r * |a-b|) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  · intro l a ha
    have h1 := hd l
    refine le_trans ?_ (Finset.single_le_sum (f := fun l : Fin r => M/(|(RR k r η).derivative.eval (zz η k l)| * η)) (fun l _ => by positivity) (Finset.mem_univ l))
    have := hdist a l ha
    have := hM a ha
    show _ ≤ M/(|(RR k r η).derivative.eval (zz η k l)| * η)
    gcongr

set_option maxHeartbeats 1000000 in
lemma upper_core (k r : ℕ) (s η δ σ : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hη : 0 < η) (hη1 : η ≤ 1/2) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : r < k)
    (hσ : ∑ i ∈ Finset.range k, (1/(k:ℝ))*(s*Real.sin (vv k i)/Real.sqrt (1-(yy s k i)^2)) ≤ σ) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ x : ℝ, |x| ≤ 1-δ → |(Polynomial.Chebyshev.T ℝ m).eval x| ≤ s → (∀ i, x ≠ YY m k r s η i) →
      ∑ i, |∏ j ∈ Finset.univ.erase i, (x - YY m k r s η j)/(YY m k r s η i - YY m k r s η j)| ≤ 2/Real.pi*σ*Real.log m + C := by
  have hpi := Real.pi_pos
  obtain ⟨CR, Cz, hCR, hCz, hR0, hR1, hR2⟩ := RR_facts k r η hη hη1 hr
  obtain ⟨L, hL0, hL⟩ := poly_lip (Polynomial.Chebyshev.T ℝ k) 1
  set θ0 := Real.arccos (1-δ) with hθ0
  have hθ0p : 0 < θ0 := Real.arccos_pos.2 (by linarith)
  have hLk : 0 ≤ L * s⁻¹ := by positivity
  set C2 := 4*((L * s⁻¹)*(1+Real.pi*(1/θ0+1/θ0))) + (1/θ0+1/θ0) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  set w : ℕ → ℝ := fun i => (1/(k:ℝ))*(s*Real.sin (vv k i)/Real.sqrt (1-(yy s k i)^2)) with hw
  have hw0 : ∀ i ∈ Finset.range k, 0 ≤ w i := by
    intro i hi
    obtain ⟨c1, c2, _⟩ := vv_facts k i (Finset.mem_range.1 hi)
    have : 0 < Real.sin (vv k i) := Real.sin_pos_of_pos_of_lt_pi c1 c2
    simp only [hw]; positivity
  refine ⟨σ*(2/Real.pi + C2 + CR) + r*Cz, ?_⟩
  intro m hm x hx hTx hne
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmr0 : (0:ℝ) < m := by linarith
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hmr
  have hxx := abs_le.1 hx
  have hx1 : |x| ≤ 1 := by linarith
  set θ := Real.arccos x with hθ
  have hcos : Real.cos θ = x := Real.cos_arccos (by linarith) (by linarith)
  have hθ1 : θ0 ≤ θ := Real.arccos_le_arccos hxx.2
  have hθ2 : θ0 ≤ Real.pi - θ := by
    have : θ ≤ Real.pi - θ0 := by
      rw [hθ0, ← Real.arccos_neg]; exact Real.arccos_le_arccos (by linarith)
    linarith
  have hT : (Polynomial.Chebyshev.T ℝ m).eval x = Real.cos (m*θ) := by rw [← hcos, T_cos]
  have hsT : |s⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0]; linarith
  set Pv := |(PP m k s).eval x| with hPv
  have hPv0 : 0 ≤ Pv := abs_nonneg _
  have hPv1 : Pv ≤ 1 := by
    rw [hPv, PP_eval]
    have h := abs_le.1 hsT
    rw [← Real.cos_arccos h.1 h.2, T_cos]; exact Real.abs_cos_le_one _
  obtain ⟨F1, F2, F3⟩ := FF_facts m k r hm s η hs0 hs1 hη hη1 hr
  have hlag := lag_poly (YY m k r s η) (YY_inj m k r hm s η hs0 hs1 hη hr) _ F1 F2 F3 x hne
  simp_rw [hlag]
  rw [Fintype.sum_sum_type]
  have hB : ∑ l : Fin r, |(PP m k s * RR k r η).eval x|/(|(PP m k s * RR k r η).derivative.eval (YY m k r s η (Sum.inr l))| * |x - YY m k r s η (Sum.inr l)|) ≤ r*Cz := by
    calc _ ≤ ∑ l : Fin r, Cz := by
          apply Finset.sum_le_sum; intro l _
          have e0 : YY m k r s η (Sum.inr l) = zz η k l := rfl
          have hRz : (RR k r η).eval (zz η k l) = 0 := by
            rw [RR, Lagrange.eval_nodal]; exact Finset.prod_eq_zero (Finset.mem_univ l) (sub_self _)
          have hbig := PP_big m k s hs0 hs1 (zz η k l) (by linarith [(zz_facts η hη hη1 k l (l.2.trans hr)).1])
          rw [e0, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, hRz, mul_zero, zero_add, abs_mul, abs_mul]
          refine le_trans ?_ (hR2 l x hx1)
          have hb2 : 1 ≤ |(PP m k s).eval (zz η k l)| := hbig.trans (le_abs_self _)
          have hb0 : 0 < |(PP m k s).eval (zz η k l)| := by linarith
          rw [mul_assoc, mul_div_mul_comm]
          apply mul_le_of_le_one_left (by positivity)
          rw [div_le_one hb0]; linarith
      _ = _ := by simp
  have hA : ∑ q : Fin m × Fin k, |(PP m k s * RR k r η).eval x|/(|(PP m k s * RR k r η).derivative.eval (YY m k r s η (Sum.inl q))| * |x - YY m k r s η (Sum.inl q)|) ≤
      σ*(2/Real.pi*(1+Real.log m) + C2 + CR) := by
    rw [Fintype.sum_prod_type_right]
    have inner : ∀ i : Fin k, ∑ j : Fin m, |(PP m k s * RR k r η).eval x|/(|(PP m k s * RR k r η).derivative.eval (YY m k r s η (Sum.inl (j,i)))| * |x - YY m k r s η (Sum.inl (j,i))|) ≤
        w i * (2/Real.pi*(1+Real.log m) + C2 + CR) := by
      intro i
      have hyl := yy_lt s hs0 hs1 k i
      have hwi := hw0 i (Finset.mem_range.2 i.2)
      have hP2 : Pv ≤ (L * s⁻¹) * |Real.cos (m*θ) - yy s k i| := by
        obtain ⟨_, _, c3⟩ := vv_facts k i i.2
        have e1 : s⁻¹ * yy s k i = Real.cos (vv k i) := by unfold yy; field_simp
        have := hL (s⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval x) (s⁻¹ * yy s k i) hsT (by rw [e1]; exact Real.abs_cos_le_one _)
        rw [e1, T_cos k, c3, sub_zero, ← PP_eval, ← e1, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hs0), hT] at this
        rw [mul_assoc]; exact this
      have hns := node_sum m hm θ (yy s k i) Pv (L * s⁻¹) (by linarith) (by linarith) hyl hPv0 hPv1 hLk hP2
        (fun j hj h => hne (Sum.inl (⟨j,hj⟩, i)) (by rw [← hcos, h]; rfl))
      have hns2 : 4*(L * s⁻¹*(1+Real.pi*(1/θ+1/(Real.pi-θ)))) + (1/θ+1/(Real.pi-θ)) ≤ C2 := by
        rw [hC2]; gcongr
      have term : ∀ j : Fin m, |(PP m k s * RR k r η).eval x|/(|(PP m k s * RR k r η).derivative.eval (YY m k r s η (Sum.inl (j,i)))| * |x - YY m k r s η (Sum.inl (j,i))|) ≤
          w i * (Pv*(Real.sin (ang m (yy s k i) j)/(m * |Real.cos θ - Real.cos (ang m (yy s k i) j)|)) + CR/m) := by
        intro j
        have e0 : YY m k r s η (Sum.inl (j,i)) = Real.cos (ang m (yy s k i) j) := rfl
        have hxne : x ≠ Real.cos (ang m (yy s k i) j) := hne (Sum.inl (j,i))
        obtain ⟨n1, n2⟩ := PP_node m k hm s hs0 hs1 i j i.2 j.2
        obtain ⟨b1, b2⟩ := ang_mem m hm _ hyl j j.2
        rw [e0, hcos]
        set φ := ang m (yy s k i) j with hφ
        set Y := Real.cos φ with hY
        have hYle : |Y| ≤ 1 := Real.abs_cos_le_one _
        have hsφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi b1 b2
        have hsφ1 : Real.sin φ ≤ 1 := Real.sin_le_one _
        have hdpos : 0 < |x - Y| := abs_pos.2 (sub_ne_zero.2 hxne)
        have hRY := hR0 Y hYle
        have hRx := hR1 x Y hx1 hYle
        change |(PP m k s).derivative.eval Y| * (w i * Real.sin φ) = m at n2
        have hD : 0 < |(PP m k s).derivative.eval Y| := by
          rcases (abs_nonneg ((PP m k s).derivative.eval Y)).lt_or_eq with h | h
          · exact h
          · rw [← h, zero_mul] at n2; linarith
        rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, n1, zero_mul, add_zero, abs_mul, abs_mul]
        set D := |(PP m k s).derivative.eval Y| with hDd
        set RY := |(RR k r η).eval Y| with hRYd
        have hDi : 1/D = w i * Real.sin φ/m := by
          rw [div_eq_div_iff hD.ne' hmr0.ne']; linarith
        calc Pv * |(RR k r η).eval x|/(D * RY * |x-Y|) ≤ Pv * (RY*(1+CR * |x-Y|))/(D * RY * |x-Y|) := by gcongr
          _ = Pv * (1/D) * (1/|x-Y| + CR) := by field_simp
          _ = w i * (Pv * (Real.sin φ/(m * |x-Y|)) + (Pv * Real.sin φ) * CR/m) := by rw [hDi]; field_simp
          _ ≤ _ := by
            gcongr
            exact mul_le_of_le_one_left hCR (mul_le_one₀ hPv1 hsφ.le hsφ1)
      refine (Finset.sum_le_sum fun j _ => term j).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hwi
      have e5 := Fin.sum_univ_eq_sum_range (fun j => Pv*(Real.sin (ang m (yy s k i) j)/(m * |Real.cos θ - Real.cos (ang m (yy s k i) j)|))) m
      have e6 : ∑ _j : Fin m, CR/m = CR := by simp; field_simp
      rw [e5, e6]; linarith
    refine (Finset.sum_le_sum fun i _ => inner i).trans ?_
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range w k]
    apply mul_le_mul_of_nonneg_right hσ
    positivity
  calc _ ≤ _ := add_le_add hA hB
    _ = _ := by ring

lemma upper_row (k r : ℕ) (p η δ σ c : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hη : 0 < η) (hη1 : η ≤ 1/2) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : r < k)
    (hσ : ∑ i ∈ Finset.range k, (1/(k:ℝ))*(Real.sin (Real.pi*p/2)*Real.sin (vv k i)/Real.sqrt (1-(yy (Real.sin (Real.pi*p/2)) k i)^2)) ≤ σ)
    (hc0 : 0 ≤ c) (hc : 2/Real.pi*σ < c) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, n = m*k+r → ∃ X : Fin n → ℝ, IsRow X ∧ superlevelLength X (c*Real.log n) ≤ 2*(1-p) + 2*(2*η+δ) := by
  have hpi := Real.pi_pos
  have harg0 : 0 < Real.pi*p/2 := by positivity
  have harg1 : Real.pi*p/2 < Real.pi/2 := by nlinarith
  set s := Real.sin (Real.pi*p/2) with hs
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi harg0 (by linarith)
  have hs1 : s < 1 := by
    rw [hs, ← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl harg1
  obtain ⟨C, hC⟩ := upper_core k r s η δ σ hs0 hs1 hη hη1 hδ0 hδ1 hr hσ
  have hlogt : Tendsto (fun m : ℕ => Real.log (m:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [cheb_meas p δ hp0 hp1 hδ0 hδ1, eventually_gt_atTop 0, hlogt.eventually_ge_atTop (C/(c-2/Real.pi*σ))] with m hm1 hm hm2 n hn
  rw [div_le_iff₀ (by linarith)] at hm2
  have hmr0 : (0:ℝ) < m := by exact_mod_cast hm
  have hmn : (m:ℝ) ≤ n := by
    have : m ≤ n := by rw [hn]; nlinarith
    exact_mod_cast this
  have hlog : Real.log m ≤ Real.log n := Real.log_le_log hmr0 hmn
  have hu : 2/Real.pi*σ*Real.log m + C ≤ c*Real.log n := by nlinarith
  have hA : 0 < 1+2*η := by linarith
  have hA1 : 1 ≤ 1+2*η := by linarith
  set A := 1+2*η with hAd
  have hcard : Fintype.card ((Fin m × Fin k) ⊕ Fin r) = n := by simp [hn]
  set e : Fin n ≃ (Fin m × Fin k) ⊕ Fin r := (Fintype.equivFinOfCardEq hcard).symm with he
  set Y := YY m k r s η with hY
  have hYinj : Function.Injective Y := YY_inj m k r hm s η hs0 hs1 hη hr
  have hYle : ∀ i, |Y i| ≤ A := by
    rintro (q | l)
    · exact (Real.abs_cos_le_one _).trans hA1
    · have := zz_facts η hη hη1 k l (l.2.trans hr)
      show |zz η k l| ≤ A
      rw [abs_le]; constructor <;> linarith
  refine ⟨fun a => Y (e a)/A, ⟨?_, ?_⟩, ?_⟩
  · intro a b h
    have h' : Y (e a)/A = Y (e b)/A := h
    rw [div_left_inj' hA.ne'] at h'
    exact e.injective (hYinj h')
  · intro a
    have := abs_le.1 (hYle (e a))
    constructor
    · show -1 ≤ Y (e a)/A
      rw [le_div_iff₀ hA]; linarith
    · show Y (e a)/A ≤ 1
      rw [div_le_iff₀ hA]; linarith
  · have hL : ∀ x, lebesgueFunction (fun a => Y (e a)/A) x = ∑ i, |∏ j ∈ Finset.univ.erase i, (A*x - Y j)/(Y i - Y j)| := by
      intro x
      unfold lebesgueFunction
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.prod_equiv e (by simp) fun j _ => ?_
      have e1 : x - Y (e j)/A = (A*x - Y (e j))/A := by field_simp
      show (x - Y (e j)/A)/(Y (e a)/A - Y (e j)/A) = _
      rw [e1, ← sub_div, div_div_div_cancel_right₀ hA.ne']
    set E := {y : ℝ | |y| ≤ 1-δ ∧ s < |(Polynomial.Chebyshev.T ℝ m).eval y|} with hE
    set B := E ∪ (Set.Icc (-A) (-(1-δ)) ∪ (Set.Icc (1-δ) A ∪ Set.range Y)) with hB
    have hsub : {x : ℝ | x ∈ Set.Icc (-1:ℝ) 1 ∧ c*Real.log n < lebesgueFunction (fun a => Y (e a)/A) x} ⊆ (fun x => A*x) ⁻¹' B := by
      rintro x ⟨hx1, hx2⟩
      rw [hL] at hx2
      show A*x ∈ B
      have a1 : -A ≤ A*x := by nlinarith [hx1.1]
      have a2 : A*x ≤ A := by nlinarith [hx1.2]
      by_cases h1 : A*x ≤ -(1-δ)
      · right; left; exact ⟨a1, h1⟩
      by_cases h2 : 1-δ ≤ A*x
      · right; right; left; exact ⟨h2, a2⟩
      by_cases h3 : ∃ i, A*x = Y i
      · obtain ⟨i, hi⟩ := h3
        right; right; right; exact ⟨i, hi.symm⟩
      push Not at h1 h2 h3
      have h4 : |A*x| ≤ 1-δ := abs_le.2 ⟨h1.le, h2.le⟩
      left
      refine ⟨h4, ?_⟩
      by_contra h5
      have := hC m hm (A*x) h4 (not_lt.1 h5) h3
      linarith
    have hvB : MeasureTheory.volume B ≤ ENNReal.ofReal (2*(1-p) + 2*(2*η+δ)) := by
      calc MeasureTheory.volume B ≤ MeasureTheory.volume E + (MeasureTheory.volume (Set.Icc (-A) (-(1-δ))) + (MeasureTheory.volume (Set.Icc (1-δ) A) + MeasureTheory.volume (Set.range Y))) := by
            refine (MeasureTheory.measure_union_le _ _).trans ?_
            gcongr
            refine (MeasureTheory.measure_union_le _ _).trans ?_
            gcongr
            exact MeasureTheory.measure_union_le _ _
        _ ≤ ENNReal.ofReal (2*(1-p)) + (ENNReal.ofReal (2*η+δ) + (ENNReal.ofReal (2*η+δ) + 0)) := by
            rw [(Set.finite_range Y).measure_zero, Real.volume_Icc, Real.volume_Icc]
            gcongr
            · rw [hAd]; linarith
            · rw [hAd]; linarith
        _ = _ := by
            rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity)]
            congr 1; ring
    unfold superlevelLength
    apply ENNReal.toReal_le_of_le_ofReal
    · have : 0 < 1-p := by linarith
      positivity
    · refine (MeasureTheory.measure_mono hsub).trans ?_
      rw [Real.volume_preimage_mul_left hA.ne']
      refine le_trans ?_ hvB
      apply mul_le_of_le_one_left zero_le
      rw [ENNReal.ofReal_le_one, abs_of_pos (inv_pos.2 hA)]
      exact inv_le_one_of_one_le₀ hA1

lemma upper_final (c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ X : Fin n → ℝ, IsRow X ∧
    superlevelLength X (c*Real.log n) ≤ max 0 (2 - Real.pi*c) + ε := by
  have hpi := Real.pi_pos
  rcases eq_or_lt_of_le hc with h0 | hcp
  · subst h0
    refine Eventually.of_forall fun n => ⟨fun i => 1/((i:ℝ)+1), ⟨?_, ?_⟩, ?_⟩
    · intro a b h
      have h' : 1/(((a:ℕ):ℝ)+1) = 1/(((b:ℕ):ℝ)+1) := h
      have ha : ((a:ℕ):ℝ)+1 ≠ 0 := by positivity
      have hb : ((b:ℕ):ℝ)+1 ≠ 0 := by positivity
      rw [div_eq_div_iff ha hb] at h'
      exact Fin.ext (by have : ((a:ℕ):ℝ) = (b:ℕ) := by linarith
                        exact_mod_cast this)
    · intro a
      have : (0:ℝ) ≤ ((a:ℕ):ℝ) := by positivity
      constructor
      · exact le_trans (by norm_num) (show (0:ℝ) ≤ 1/(((a:ℕ):ℝ)+1) by positivity)
      · show 1/(((a:ℕ):ℝ)+1) ≤ 1
        rw [div_le_one (by positivity)]; linarith
    · unfold superlevelLength
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      refine (MeasureTheory.measure_mono (t := Set.Icc (-1:ℝ) 1) fun x hx => hx.1).trans ?_
      rw [Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      have := le_max_right 0 (2-Real.pi*0)
      linarith
  · set q := min (Real.pi*c/2) 1 with hq
    have hq0 : 0 < q := lt_min (by positivity) one_pos
    have hq1 : q ≤ 1 := min_le_right _ _
    have hq2 : q ≤ Real.pi*c/2 := min_le_left _ _
    have hqm : 2*(1-q) ≤ max 0 (2-Real.pi*c) := by
      rcases min_choice (Real.pi*c/2) 1 with h | h
      · rw [hq, h]; exact le_trans (by linarith) (le_max_right _ _)
      · rw [hq, h]; exact le_trans (by linarith) (le_max_left _ _)
    set t := min (ε/8) (q/2) with ht
    have ht0 : 0 < t := lt_min (by positivity) (by positivity)
    have ht1 : t ≤ ε/8 := min_le_left _ _
    have ht2 : t ≤ q/2 := min_le_right _ _
    set p := q - t with hp
    have hp0 : 0 < p := by linarith
    have hp1 : p < 1 := by linarith
    set η := min (ε/16) (1/4) with hη
    have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
    have hη1 : η ≤ ε/16 := min_le_left _ _
    have hη2 : η ≤ 1/4 := min_le_right _ _
    have harg0 : 0 < Real.pi*p/2 := by positivity
    have harg1 : Real.pi*p/2 < Real.pi/2 := by nlinarith
    have hs0 : 0 < Real.sin (Real.pi*p/2) := Real.sin_pos_of_pos_of_lt_pi harg0 (by linarith)
    have hs1 : Real.sin (Real.pi*p/2) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl harg1
    obtain ⟨k, hk, hk2⟩ := riemann _ hs0 hs1 (t/2) (by positivity)
    rw [Real.arcsin_sin (by linarith) (by linarith)] at hk2
    have hσ2 : 2/Real.pi*(Real.pi*p/2) + t/2 = p + t/2 := by field_simp
    rw [hσ2] at hk2
    have hcσ : 2/Real.pi*(p+t/2) < c := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpi]; linarith
    have hall : ∀ r ∈ Set.Iio k, ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, n = m*k+r → ∃ X : Fin n → ℝ, IsRow X ∧ superlevelLength X (c*Real.log n) ≤ 2*(1-p) + 2*(2*η+η) :=
      fun r hr => upper_row k r p η η (p+t/2) c hp0 hp1 hη0 (by linarith) hη0 (by linarith) hr hk2 hc hcσ
    have hall2 := (Filter.eventually_all_finite (Set.finite_Iio k)).2 hall
    obtain ⟨N, hN⟩ := eventually_atTop.1 hall2
    filter_upwards [eventually_ge_atTop (N*k)] with n hn
    obtain ⟨X, hX1, hX2⟩ := hN (n/k) ((Nat.le_div_iff_mul_le hk).2 hn) (n%k) (Nat.mod_lt _ hk) n (Nat.div_add_mod' n k).symm
    exact ⟨X, hX1, hX2.trans (by linarith)⟩

end Prove2MeLebesgueLengths.Proof_sharp_asymptotic_length

open Prove2MeLebesgueLengths.Proof_sharp_asymptotic_length

theorem Prove2MeLebesgueLengths.sharp_asymptotic_length (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ =>
      sInf {r : ℝ | ∃ X : Fin n → ℝ, IsRow X ∧
        r = superlevelLength X (c * Real.log (n : ℝ))})
      atTop (𝓝 (max 0 (2 - Real.pi * c))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [lower_final c hc (ε/2) (by positivity), upper_final c hc (ε/2) (by positivity)] with n h1 h2
  obtain ⟨X, hX, hX2⟩ := h2
  have hbd : ∀ r ∈ {r : ℝ | ∃ X : Fin n → ℝ, IsRow X ∧ r = superlevelLength X (c * Real.log (n : ℝ))}, max 0 (2-Real.pi*c) - ε/2 ≤ r := by
    rintro r ⟨Z, hZ, rfl⟩
    have a1 := h1 Z hZ
    have a2 : 0 ≤ superlevelLength Z (c * Real.log (n : ℝ)) := ENNReal.toReal_nonneg
    rcases max_choice 0 (2-Real.pi*c) with h | h <;> rw [h] <;> linarith
  have hmem : superlevelLength X (c * Real.log (n : ℝ)) ∈ {r : ℝ | ∃ X : Fin n → ℝ, IsRow X ∧ r = superlevelLength X (c * Real.log (n : ℝ))} := ⟨X, hX, rfl⟩
  have b1 := le_csInf (Set.nonempty_of_mem hmem) hbd
  have b2 := csInf_le ⟨_, fun r hr => hbd r hr⟩ hmem
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
