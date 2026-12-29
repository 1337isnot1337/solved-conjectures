-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeIntrinsicVolumeCounterexamples.Proof_factorial_sequences_impossible.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeIntrinsicVolumeCounterexamples

open Prove2MeIntrinsicVolumeCounterexamples

open scoped BigOperators

namespace Prove2MeIntrinsicVolumeCounterexamples.Proof_factorial_sequences_impossible

open MeasureTheory ProbabilityTheory in
lemma pv_gauss_density (d : ℕ) : stdGaussian (E d) = (volume : Measure (E d)).withDensity
    (fun x => ENNReal.ofReal ((2*Real.pi)^(-(d:ℝ)/2) * Real.exp (-‖x‖^2/2))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hint : Integrable (fun x : E d => (2*Real.pi)^(-(d:ℝ)/2) * Real.exp (-‖x‖^2/2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := (1/2 : ℂ)) (by norm_num) 0 (0 : E d)).norm
    refine (h.congr ?_).const_mul _
    filter_upwards with x
    rw [Complex.norm_exp]
    congr 1
    simp only [zero_mul, add_zero]
    have : (-(1/2:ℂ) * (‖x‖:ℂ)^2) = ((-‖x‖^2/2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  haveI : IsFiniteMeasure ((volume : Measure (E d)).withDensity
    (fun x => ENNReal.ofReal ((2*Real.pi)^(-(d:ℝ)/2) * Real.exp (-‖x‖^2/2)))) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := (1/2 : ℂ)) (by norm_num) Complex.I t
  have e : ∀ x : E d, (ENNReal.ofReal ((2*Real.pi)^(-(d:ℝ)/2) * Real.exp (-‖x‖^2/2))).toReal •
      Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I) = (((2*Real.pi)^(-(d:ℝ)/2) : ℝ) : ℂ) *
      Complex.exp (-(1/2 : ℂ) * (‖x‖:ℂ)^2 + Complex.I * ((inner ℝ t x : ℝ) : ℂ)) := by
    intro x
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, h, ← mul_assoc]
  have h2 : (((2*Real.pi)^(-(d:ℝ)/2) : ℝ) : ℂ) * ((Real.pi:ℂ) / (1/2)) ^ ((Fintype.card (Fin d) : ℂ)/2) = 1 := by
    have : ((Real.pi:ℂ) / (1/2)) = ((2*Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this, Fintype.card_fin]
    have h3 : ((d:ℂ)/2) = (((d:ℝ)/2 : ℝ) : ℂ) := by push_cast; ring
    rw [h3, ← Complex.ofReal_cpow hpi.le, ← Complex.ofReal_mul, ← Real.rpow_add hpi]
    rw [show -(d:ℝ)/2 + (d:ℝ)/2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [h2, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

noncomputable def pvW {d : ℕ} (P : Set (E d)) : ℝ :=
  ∫ x : E d, (2*Real.pi)^(-(d:ℝ)/2) * Real.exp (-(Metric.infDist x P)^2/2)

noncomputable def pvh {d : ℕ} (P : Set (E d)) (x : E d) : ℝ :=
  sSup ((fun t => inner ℝ x t) '' P)

noncomputable def pvM {d : ℕ} (P : Set (E d)) : ℝ :=
  ∫ x, pvh P x ∂(ProbabilityTheory.stdGaussian (E d))

noncomputable def pvg (d : ℕ) (x : E d) : ℝ := (2*Real.pi)^(-(d:ℝ)/2) * Real.exp (-‖x‖^2/2)

lemma pvh_cont {d : ℕ} (P : Set (E d)) (hc : IsCompact P) : Continuous (pvh P) := by
  unfold pvh
  exact hc.continuous_sSup (f := fun x t => inner ℝ x t) (by fun_prop)

lemma pvh_bdd {d : ℕ} (P : Set (E d)) (hc : IsCompact P) (x : E d) :
    BddAbove ((fun t => inner ℝ x t) '' P) := (hc.image (by fun_prop)).bddAbove

lemma pvh_ge {d : ℕ} (P : Set (E d)) (hc : IsCompact P) (x t : E d) (ht : t ∈ P) :
    inner ℝ x t ≤ pvh P x := le_csSup (pvh_bdd P hc x) ⟨t, ht, rfl⟩

lemma pvh_att {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) (x : E d) :
    ∃ t ∈ P, pvh P x = inner ℝ x t := by
  obtain ⟨t, ht, h⟩ := (hc.image (f := fun t => inner ℝ x t) (by fun_prop)).sSup_mem (hne.image _)
  exact ⟨t, ht, h.symm⟩

lemma pvh_abs {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) (R : ℝ)
    (hR : ∀ t ∈ P, ‖t‖ ≤ R) (x : E d) : |pvh P x| ≤ R * ‖x‖ := by
  obtain ⟨t, ht, h⟩ := pvh_att P hne hc x
  rw [h]
  refine (abs_real_inner_le_norm x t).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _)

open MeasureTheory ProbabilityTheory in
lemma pv_int_norm (d : ℕ) : Integrable (fun x : E d => ‖x‖) (stdGaussian (E d)) :=
  (IsGaussian.integrable_id).norm

open MeasureTheory ProbabilityTheory in
lemma pvh_int {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) :
    Integrable (pvh P) (stdGaussian (E d)) := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  refine ((pv_int_norm d).const_mul R).mono' (pvh_cont P hc).aestronglyMeasurable ?_
  filter_upwards with x
  exact pvh_abs P hne hc R hR x

open MeasureTheory ProbabilityTheory in
lemma pv_M_mono {d : ℕ} (P Q : Set (E d)) (hne : P.Nonempty) (hP : IsCompact P) (hQ : IsCompact Q)
    (h : P ⊆ Q) : pvM P ≤ pvM Q := by
  apply integral_mono (pvh_int P hne hP) (pvh_int Q (hne.mono h) hQ)
  intro x
  exact csSup_le_csSup (pvh_bdd Q hQ x) (hne.image _) (Set.image_mono h)

open MeasureTheory ProbabilityTheory in
lemma pv_M_isom {d d' : ℕ} (g : E d →ₗᵢ[ℝ] E d') (P : Set (E d)) (hP : IsCompact P) :
    pvM (g '' P) = pvM P := by
  let L : E d' →L[ℝ] E d := ContinuousLinearMap.adjoint g.toContinuousLinearMap
  have hmap : (stdGaussian (E d')).map L = stdGaussian (E d) := by
    haveI : IsFiniteMeasure ((stdGaussian (E d')).map L) := inferInstance
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_stdGaussian, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have h := charFun_stdGaussian (g t)
    rw [charFun_apply, g.norm_map] at h
    rw [← h]
    congr 1; ext x
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  have hh : ∀ x, pvh (g '' P) x = pvh P (L x) := by
    intro x
    unfold pvh
    rw [Set.image_image]
    congr 2; ext t
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  unfold pvM
  simp_rw [hh]
  rw [← integral_map (φ := L) (f := pvh P) (by fun_prop) (pvh_cont P hP).aestronglyMeasurable, hmap]

open MeasureTheory ProbabilityTheory in
lemma pvg_nonneg (d : ℕ) (x : E d) : 0 ≤ pvg d x := by unfold pvg; positivity

open MeasureTheory ProbabilityTheory in
lemma pv_int_iff {d : ℕ} (F : E d → ℝ) :
    Integrable F (stdGaussian (E d)) ↔ Integrable (fun x => pvg d x * F x) volume := by
  rw [pv_gauss_density, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  apply iff_of_eq; congr 1; ext x
  rw [ENNReal.toReal_ofReal (by positivity)]; rfl

open MeasureTheory ProbabilityTheory in
lemma pv_int_eq {d : ℕ} (F : E d → ℝ) :
    ∫ x, F x ∂(stdGaussian (E d)) = ∫ x, pvg d x * F x := by
  rw [pv_gauss_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (by positivity)]; rfl

open MeasureTheory ProbabilityTheory in
lemma pv_shift {d : ℕ} (v : E d) (F : E d → ℝ)
    (hF : Integrable (fun x => F (x + v)) (stdGaussian (E d))) :
    Integrable (fun x => F x * Real.exp (inner ℝ x v - ‖v‖^2/2)) (stdGaussian (E d)) ∧
    ∫ x, F x * Real.exp (inner ℝ x v - ‖v‖^2/2) ∂(stdGaussian (E d)) =
      ∫ x, F (x + v) ∂(stdGaussian (E d)) := by
  have key : ∀ x : E d, pvg d x * (F x * Real.exp (inner ℝ x v - ‖v‖^2/2)) =
      (fun x => pvg d x * F (x + v)) (x - v) := by
    intro x
    simp only [sub_add_cancel, pvg]
    have : Real.exp (-‖x - v‖^2/2) = Real.exp (-‖x‖^2/2) * Real.exp (inner ℝ x v - ‖v‖^2/2) := by
      rw [← Real.exp_add]; congr 1
      rw [norm_sub_sq_real]; ring
    rw [this]; ring
  rw [pv_int_iff] at hF ⊢
  rw [pv_int_eq, pv_int_eq]
  simp_rw [key]
  exact ⟨hF.comp_sub_right v, integral_sub_right_eq_self (fun x => pvg d x * F (x + v)) v⟩

open MeasureTheory ProbabilityTheory in
lemma pv_int_exp {d : ℕ} (v : E d) :
    Integrable (fun x => Real.exp (inner ℝ x v)) (stdGaussian (E d)) ∧
    ∫ x, Real.exp (inner ℝ x v) ∂(stdGaussian (E d)) = Real.exp (‖v‖^2/2) := by
  have h := pv_shift v (fun _ => (1:ℝ)) (integrable_const _)
  have e : ∀ x : E d, Real.exp (inner ℝ x v) = Real.exp (‖v‖^2/2) * (1 * Real.exp (inner ℝ x v - ‖v‖^2/2)) := by
    intro x; rw [one_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [e]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2]; simp

open MeasureTheory ProbabilityTheory in
lemma pv_int_inner {d : ℕ} (v : E d) :
    Integrable (fun x => inner ℝ x v) (stdGaussian (E d)) ∧
    ∫ x, inner ℝ x v ∂(stdGaussian (E d)) = 0 := by
  constructor
  · refine ((pv_int_norm d).mul_const ‖v‖).mono' (by fun_prop) ?_
    filter_upwards with x
    exact abs_real_inner_le_norm x v
  · have h := integral_strongDual_stdGaussian (E := E d) (innerSL ℝ v)
    simp only [innerSL_apply_apply] at h
    simp_rw [real_inner_comm v]
    exact h

open MeasureTheory ProbabilityTheory in
lemma pv_int4 {d : ℕ} (C : ℝ) (f g h : E d → ℝ) (hf : Integrable f (stdGaussian (E d))) (hg : Integrable g (stdGaussian (E d)))
   (hh : Integrable h (stdGaussian (E d))) (h1 : ∫ x, f x ∂(stdGaussian (E d)) = 0) (h2 : ∫ x, h x ∂(stdGaussian (E d)) = 0) :
   ∫ x, (f x - (g x - h x) + 1 + C) ∂(stdGaussian (E d)) = 1 + C - ∫ x, g x ∂(stdGaussian (E d)) := by
  have e : ∀ x, f x - (g x - h x) + 1 + C = f x + h x - g x + (1 + C) := fun x => by ring
  simp_rw [e]
  rw [integral_add (f := fun x => f x + h x - g x) ((hf.add hh).sub hg) (integrable_const _), integral_sub (f := fun x => f x + h x) (hf.add hh) hg, integral_add hf hh, h1, h2]
  simp; ring

open MeasureTheory ProbabilityTheory in
lemma pv_gain (ρ R C : ℝ) (hρ : 0 < ρ) (hC : 0 < C) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (d : ℕ) (Q : Set (E d)) (w z : E d), IsCompact Q → w ∈ Q →
      (∀ t ∈ Q, ‖t - w‖ ≤ ρ/4) → ρ ≤ ‖z - w‖ → ‖z - w‖ ≤ R → pvM Q ≤ C →
      pvM Q + δ ≤ pvM (insert z Q) := by
  set s : ℝ := 2*(C+1)/ρ^2 with hs
  have hs0 : 0 < s := by positivity
  set B : ℝ := Real.exp ((2*s+1)^2*R^2/2) with hB
  have hB0 : 0 < B := Real.exp_pos _
  refine ⟨1/B, by positivity, ?_⟩
  intro d Q w z hQ hw hsm h1 h2 h3
  set y := z - w with hy
  have hQne : Q.Nonempty := ⟨w, hw⟩
  let Z : E d → ℝ := fun x => inner ℝ x z - pvh Q x
  have hZi : Integrable Z (stdGaussian (E d)) := (pv_int_inner z).1.sub (pvh_int Q hQne hQ)
  have hins : ∀ x, pvh (insert z Q) x = pvh Q x + max (Z x) 0 := by
    intro x
    have hic := hQ.insert z
    apply le_antisymm
    · obtain ⟨t, ht, h⟩ := pvh_att _ (Set.insert_nonempty z Q) hic x
      rw [h]
      rcases ht with rfl | ht
      · have := le_max_left (Z x) 0
        simp only [Z] at this ⊢; linarith
      · have := le_max_right (Z x) 0
        have := pvh_ge Q hQ x t ht
        linarith
    · have ha : inner ℝ x z ≤ pvh (insert z Q) x := pvh_ge _ hic x z (Set.mem_insert _ _)
      have hb : pvh Q x ≤ pvh (insert z Q) x := by
        obtain ⟨t, ht, h⟩ := pvh_att Q hQne hQ x
        rw [h]; exact pvh_ge _ hic x t (Set.mem_insert_of_mem _ ht)
      rw [← le_sub_iff_add_le']
      apply max_le
      · simp only [Z]; linarith
      · linarith
  have hZpi : Integrable (fun x => max (Z x) 0) (stdGaussian (E d)) := hZi.pos_part
  set D := ∫ x, max (Z x) 0 ∂(stdGaussian (E d)) with hD
  have hMi : pvM (insert z Q) = pvM Q + D := by
    unfold pvM
    simp_rw [hins]
    rw [integral_add (pvh_int Q hQne hQ) hZpi]
  rw [hMi]
  suffices 1/B ≤ D by linarith
  have hlow : ∀ x : E d, inner ℝ x y - (pvh Q x - inner ℝ x w) + 1 + C ≤ Z (x + s • y) := by
    intro x
    obtain ⟨t, ht, h⟩ := pvh_att Q hQne hQ (x + s • y)
    simp only [Z]
    rw [h]
    have e1 : inner ℝ (x + s • y) z - inner ℝ (x + s • y) t
      = inner ℝ x y - (inner ℝ x t - inner ℝ x w) + (s * ‖y‖^2 - s * inner ℝ y (t - w)) := by
      have : z = y + w := by rw [hy]; abel
      rw [this]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_sub_right,
        real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      ring
    rw [e1]
    have e2 := pvh_ge Q hQ x t ht
    have e3 : inner ℝ y (t - w) ≤ ‖y‖ * (ρ/4) := (real_inner_le_norm _ _).trans (by gcongr; exact hsm t ht)
    have e4 : ρ^2/2 ≤ ‖y‖^2 - inner ℝ y (t-w) := by nlinarith
    have e5 : s * (ρ^2/2) = 1 + C := by rw [hs]; field_simp; ring
    have e6 := mul_le_mul_of_nonneg_left e4 hs0.le
    linarith
  have hZs : Integrable (fun x => Z (x + s • y)) (stdGaussian (E d)) := by
    have hl : ∀ x : E d, Z (x + s • y) = (inner ℝ x z + s * inner ℝ y z) - pvh Q (x + s • y) := by
      intro x; simp only [Z, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    simp_rw [hl]
    refine ((pv_int_inner z).1.add (integrable_const _)).sub ?_
    obtain ⟨K, hK⟩ := hQ.isBounded.exists_norm_le
    refine (((pv_int_norm d).add (integrable_const ‖s • y‖)).const_mul K).mono'
      ((pvh_cont Q hQ).comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with x
    obtain ⟨t, ht, h⟩ := pvh_att Q hQne hQ (x + s • y)
    rw [h]
    refine (abs_real_inner_le_norm _ t).trans ?_
    rw [mul_comm]
    exact mul_le_mul (hK t ht) (norm_add_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (hK t ht))
  obtain ⟨hsh1, hsh2⟩ := pv_shift (s • y) Z hZs
  have hone : 1 ≤ ∫ x, Z (x + s • y) ∂(stdGaussian (E d)) := by
    have hi : Integrable (fun x : E d => inner ℝ x y - (pvh Q x - inner ℝ x w) + 1 + C) (stdGaussian (E d)) :=
      (((pv_int_inner y).1.sub ((pvh_int Q hQne hQ).sub (pv_int_inner w).1)).add (integrable_const _)).add (integrable_const _)
    refine le_trans ?_ (integral_mono hi hZs hlow)
    rw [pv_int4 C (fun x : E d => inner ℝ x y) (pvh Q) (fun x => inner ℝ x w) (pv_int_inner y).1
      (pvh_int Q hQne hQ) (pv_int_inner w).1 (pv_int_inner y).2 (pv_int_inner w).2]
    change _ ≤ 1 + C - pvM Q
    linarith
  rw [← hsh2] at hone
  have hup : ∀ x : E d, Z x * Real.exp (inner ℝ x (s • y) - ‖s • y‖^2/2) ≤
      (1/(2*B)) * Real.exp (inner ℝ x ((2*s+1) • y)) + (B/2) * max (Z x) 0 := by
    intro x
    set W := Real.exp (inner ℝ x (s • y) - ‖s • y‖^2/2) with hW
    have hW0 : 0 < W := Real.exp_pos _
    rcases le_or_gt (Z x) 0 with h0 | h0
    · have h5 : Z x * W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hW0.le
      rw [max_eq_right h0]
      have : 0 ≤ (1/(2*B)) * Real.exp (inner ℝ x ((2*s+1) • y)) := by positivity
      linarith
    · rw [max_eq_left h0.le]
      have a1 : Z x ≤ inner ℝ x y := by
        have := pvh_ge Q hQ x w hw
        simp only [Z, hy, inner_sub_right]; linarith
      have a2 : Z x ≤ Real.exp (inner ℝ x y) := by
        have := Real.add_one_le_exp (inner ℝ x y : ℝ); linarith
      have a3 : Z x * W^2 ≤ Real.exp (inner ℝ x ((2*s+1) • y)) := by
        calc Z x * W^2 ≤ Real.exp (inner ℝ x y) * Real.exp (2 * inner ℝ x (s • y)) := by
              apply mul_le_mul a2 _ (by positivity) (Real.exp_pos _).le
              rw [hW, ← Real.exp_nat_mul]
              apply Real.exp_le_exp.2
              push_cast
              have := sq_nonneg ‖s • y‖
              linarith
          _ = _ := by
              rw [← Real.exp_add]; congr 1
              simp only [inner_smul_right]; ring
      have a4 : Z x * W ≤ (1/(2*B)) * (Z x * W^2) + (B/2) * Z x := by
        have : 0 ≤ Z x * (W - B)^2 / (2*B) := by positivity
        have e : (1/(2*B)) * (Z x * W^2) + (B/2) * Z x - Z x * W = Z x * (W - B)^2 / (2*B) := by
          field_simp; ring
        linarith
      have a5 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 1/(2*B) by positivity)
      linarith
  have hE := pv_int_exp ((2*s+1) • y)
  have hfin := hone.trans (integral_mono hsh1 ((hE.1.const_mul _).add (hZpi.const_mul _)) hup)
  simp only [Pi.add_apply] at hfin
  rw [integral_add (hE.1.const_mul _) (hZpi.const_mul _), integral_const_mul, integral_const_mul, hE.2, ← hD] at hfin
  have hEB : Real.exp (‖(2*s+1) • y‖^2/2) ≤ B := by
    rw [hB]; apply Real.exp_le_exp.2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    gcongr
  have : 1/(2*B) * Real.exp (‖(2*s+1) • y‖^2/2) ≤ 1/2 := by
    calc _ ≤ 1/(2*B) * B := by gcongr
      _ = 1/2 := by field_simp
  rw [div_le_iff₀ hB0]
  linarith

noncomputable def pvF {d : ℕ} (P : Set (E d)) (x : E d) : ℝ :=
  (‖x‖^2 - (Metric.infDist x P)^2)/2

open MeasureTheory ProbabilityTheory in
lemma pvW_eq {d : ℕ} (P : Set (E d)) :
    pvW P = ∫ x, Real.exp (pvF P x) ∂(stdGaussian (E d)) := by
  rw [pv_int_eq]
  unfold pvW
  congr 1; ext x
  unfold pvg pvF
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma pvF_cont {d : ℕ} (P : Set (E d)) : Continuous (pvF P) := by
  unfold pvF
  have := Metric.continuous_infDist_pt P
  fun_prop

open scoped Pointwise in
lemma pvF_le {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) (l : ℝ) (hl : 0 < l)
    (x : E d) : pvF (l • P) x ≤ l * pvh P x := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := (hc.smul l).exists_infDist_eq_dist (hne.smul_set) x
  unfold pvF
  simp only at h
  rw [h, dist_eq_norm, norm_sub_sq_real, inner_smul_right]
  have := mul_le_mul_of_nonneg_left (pvh_ge P hc x t ht) hl.le
  nlinarith [sq_nonneg ‖l • t‖]

open scoped Pointwise in
lemma pvF_ge {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) (R : ℝ)
    (hR : ∀ t ∈ P, ‖t‖ ≤ R) (l : ℝ)
    (x : E d) : l * pvh P x - R^2/2 * l^2 ≤ pvF (l • P) x := by
  obtain ⟨t, ht, h⟩ := pvh_att P hne hc x
  have h1 : Metric.infDist x (l • P) ≤ dist x (l • t) :=
    Metric.infDist_le_dist_of_mem (Set.smul_mem_smul_set ht)
  have h2 := pow_le_pow_left₀ Metric.infDist_nonneg h1 2
  rw [dist_eq_norm, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg t) (hR t ht) 2
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg l)
  unfold pvF
  rw [h]; linarith

open MeasureTheory ProbabilityTheory in
lemma pv_dom {d : ℕ} (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun x : E d => (R*‖x‖)^2 * Real.exp (R*‖x‖)) (stdGaussian (E d)) ∧
    Integrable (fun x : E d => Real.exp (R*‖x‖)) (stdGaussian (E d)) := by
  obtain ⟨C, hC, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (E d))
  have hb : ∀ x : E d, Real.exp (3 * (R * ‖x‖)) ≤ Real.exp ((3*R)^2/(4*C)) * Real.exp (C*‖x‖^2) := by
    intro x
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : 0 ≤ (2*C*‖x‖ - 3*R)^2/(4*C) := by positivity
    have e : (3*R)^2/(4*C) + C*‖x‖^2 - 3 * (R * ‖x‖) = (2*C*‖x‖ - 3*R)^2/(4*C) := by
      field_simp; ring
    linarith
  constructor
  · refine (hi.const_mul (Real.exp ((3*R)^2/(4*C)))).mono' (by fun_prop) ?_
    filter_upwards with x
    have h0 : 0 ≤ R * ‖x‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (hb x)
    have h1 : R*‖x‖ ≤ Real.exp (R*‖x‖) := by linarith [Real.add_one_le_exp (R*‖x‖)]
    calc _ ≤ (Real.exp (R*‖x‖))^2 * Real.exp (R*‖x‖) := by gcongr
      _ = _ := by rw [← pow_succ, ← Real.exp_nat_mul]; norm_num
  · refine (hi.const_mul (Real.exp ((3*R)^2/(4*C)))).mono' (by fun_prop) ?_
    filter_upwards with x
    have h0 : 0 ≤ R * ‖x‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (hb x)
    apply Real.exp_le_exp.2; linarith

open MeasureTheory ProbabilityTheory in
open scoped Pointwise in
lemma pvF_expint {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) :
    Integrable (fun x => Real.exp (pvF P x)) (stdGaussian (E d)) := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := by obtain ⟨t, ht⟩ := hne; exact (norm_nonneg t).trans (hR t ht)
  refine (pv_dom (d := d) R hR0).2.mono' ((pvF_cont P).rexp).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.2
  have h1 := pvF_le P hne hc 1 one_pos x
  rw [one_smul ℝ, one_mul] at h1
  exact h1.trans ((le_abs_self _).trans (pvh_abs P hne hc R hR x))

open MeasureTheory ProbabilityTheory in
lemma pv_W_pos {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) : 0 < pvW P := by
  rw [pvW_eq]
  exact integral_exp_pos (pvF_expint P hne hc)

open MeasureTheory ProbabilityTheory in
open scoped Pointwise in
lemma pv_W_lower {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) :
    ∃ C : ℝ, ∀ l : ℝ, 0 < l → 1 + l * pvM P - C * l^2 ≤ pvW (l • P) := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  refine ⟨R^2/2, fun l hl => ?_⟩
  rw [pvW_eq]
  have hi : Integrable (fun x : E d => l * pvh P x + (1 - R^2/2*l^2)) (stdGaussian (E d)) :=
    ((pvh_int P hne hc).const_mul l).add (integrable_const _)
  refine le_trans (le_of_eq ?_) (integral_mono hi (pvF_expint _ hne.smul_set (hc.smul l)) (fun x => ?_))
  · rw [integral_add ((pvh_int P hne hc).const_mul l) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    unfold pvM; ring
  · have := pvF_ge P hne hc R hR l x
    have := Real.add_one_le_exp (pvF (l • P) x)
    simp only; linarith

lemma pv_exp_quad (y : ℝ) : Real.exp y ≤ 1 + y + y^2 * Real.exp |y| := by
  have h2 := Real.add_one_le_exp (-y)
  have h3 := Real.exp_pos y
  have h4 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h5 : Real.exp y * (1 - y) ≤ 1 := by nlinarith
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sub_nonneg.2 h5)]
  · have h6 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    have h7 : Real.exp y ≤ 1 + y + y^2 := by
      have : (1 - y) * Real.exp y ≤ (1 - y) * (1 + y + y^2) := by
        nlinarith [mul_nonneg (sq_nonneg y) (neg_nonneg.2 h)]
      exact le_of_mul_le_mul_left this (by linarith)
    nlinarith [sq_nonneg y]

open MeasureTheory ProbabilityTheory in
open scoped Pointwise in
lemma pv_W_upper {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) :
    ∃ C : ℝ, ∀ l : ℝ, 0 < l → l ≤ 1 → pvW (l • P) ≤ 1 + l * pvM P + C * l^2 := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := by obtain ⟨t, ht⟩ := hne; exact (norm_nonneg t).trans (hR t ht)
  refine ⟨∫ x : E d, (R*‖x‖)^2 * Real.exp (R*‖x‖) ∂(stdGaussian (E d)), fun l hl hl1 => ?_⟩
  rw [pvW_eq]
  have hd := (pv_dom (d := d) R hR0).1
  have hi1 : Integrable (fun x : E d => l * pvh P x + 1) (stdGaussian (E d)) :=
    ((pvh_int P hne hc).const_mul l).add (integrable_const _)
  refine le_trans (integral_mono (pvF_expint _ hne.smul_set (hc.smul l))
    (hi1.add (hd.mul_const (l^2))) (fun x => ?_)) (le_of_eq ?_)
  · have h1 := pvF_le P hne hc l hl x
    have h2 := pvh_abs P hne hc R hR x
    have h3 := pv_exp_quad (l * pvh P x)
    have h4 : |l * pvh P x| ≤ R*‖x‖ := by
      rw [abs_mul, abs_of_pos hl]
      calc _ ≤ 1 * |pvh P x| := by gcongr
        _ ≤ _ := by rw [one_mul]; exact h2
    have h5 : (l * pvh P x)^2 ≤ (R*‖x‖)^2 * l^2 := by
      rw [mul_pow, mul_comm]
      gcongr ?_ * _
      rw [← sq_abs]; gcongr
    have h6 : (l * pvh P x)^2 * Real.exp |l * pvh P x| ≤ (R*‖x‖)^2 * l^2 * Real.exp (R*‖x‖) := by
      gcongr
    have h7 := Real.exp_le_exp.2 h1
    simp only [Pi.add_apply]
    linarith
  · simp only [Pi.add_apply]
    rw [integral_add hi1 (hd.mul_const (l^2)), integral_add ((pvh_int P hne hc).const_mul l) (integrable_const _), integral_const_mul, integral_mul_const]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    unfold pvM; ring

lemma pv_cone_compact {d : ℕ} (z : E d) (S : Set (E d)) (hne : S.Nonempty) (hc : IsCompact S) (hconv : Convex ℝ S) :
    IsCompact (convexHull ℝ (insert z S)) := by
  have h : convexHull ℝ (insert z S) = (fun p : ℝ × E d => (1 - p.1) • z + p.1 • p.2) '' (Set.Icc 0 1 ×ˢ S) := by
    rw [convexHull_insert hne, hconv.convexHull_eq]
    ext x
    simp only [convexJoin_singleton_left, Set.mem_iUnion, segment_eq_image, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨p, hp, t, ht, rfl⟩; exact ⟨t, p, ⟨ht, hp⟩, rfl⟩
    · rintro ⟨t, p, ⟨ht, hp⟩, rfl⟩; exact ⟨p, hp, t, ht, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod hc).image (by fun_prop)

lemma pv_join {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : Set H)
    (hconv : Convex ℝ K) {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P)
    (hPconv : Convex ℝ P)
    (a : H) (f : E d →ₗᵢ[ℝ] H) (hf : (fun x => a + f x) '' P ⊆ K) (z : H) (hz : z ∈ K) :
    ∃ (d' : ℕ) (g : E d →ₗᵢ[ℝ] E d') (z' : E d'),
      (∀ p, ‖z' - g p‖ = ‖z - (a + f p)‖) ∧
      FiniteSection K (convexHull ℝ (insert z' (g '' P))) := by
  let S : Submodule ℝ H := LinearMap.range f.toLinearMap ⊔ Submodule.span ℝ {z - a}
  haveI : FiniteDimensional ℝ S := inferInstance
  let b := stdOrthonormalBasis ℝ S
  let e : S ≃ₗᵢ[ℝ] E (Module.finrank ℝ S) := b.repr
  have hfS : ∀ x, f x ∈ S := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have hzS : z - a ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  let f' : E d →ₗᵢ[ℝ] S :=
    { toLinearMap := f.toLinearMap.codRestrict S hfS
      norm_map' := fun x => f.norm_map x }
  have hf' : ∀ x, ((f' x : S) : H) = f x := fun x => rfl
  let g : E d →ₗᵢ[ℝ] E (Module.finrank ℝ S) := e.toLinearIsometry.comp f'
  let k : E (Module.finrank ℝ S) →ₗᵢ[ℝ] H := S.subtypeₗᵢ.comp e.symm.toLinearIsometry
  have hkg : ∀ x, k (g x) = f x := by
    intro x
    rw [← hf']
    simp [k, g]
  have hkz : k (e ⟨z - a, hzS⟩) = z - a := by simp [k]
  refine ⟨_, g, e ⟨z - a, hzS⟩, ?_, ?_, ?_, ?_, a, k, ?_⟩
  · intro p
    rw [← k.norm_map, map_sub, hkg, hkz]
    congr 1; abel
  · exact (Set.insert_nonempty _ _).convexHull
  · exact pv_cone_compact _ _ (hne.image _) (hc.image g.continuous) (hPconv.linear_image g.toLinearMap)
  · exact convex_convexHull _ _
  · rw [Set.image_subset_iff]
    apply convexHull_min
    · rintro _ (rfl | ⟨p, hp, rfl⟩)
      · simp only [Set.mem_preimage, hkz]; simpa using hz
      · simp only [Set.mem_preimage, hkg]; exact hf ⟨p, hp, rfl⟩
    · have : (fun x => a + k x) ⁻¹' K = k.toLinearMap ⁻¹' ((fun x => a + x) ⁻¹' K) := rfl
      rw [this]
      exact (hconv.translate_preimage_right a).linear_preimage _

open Polynomial in
lemma pv_hurwitz (n : ℕ) : ∀ (p : Polynomial ℝ), p.natDegree ≤ n → (∀ z : ℂ, 0 < z.re → aeval z p ≠ 0) →
    0 < p.eval 1 → ∀ k, 0 ≤ p.coeff k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hp h1 k
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at h1 ⊢
    rw [eval_C] at h1
    rw [coeff_C]; split_ifs
    · exact h1.le
    · exact le_rfl
  have hdeg : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    rw [degree_map]
    intro h; rw [natDegree_eq_of_degree_eq_some h] at h0; exact lt_irrefl _ h0
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hz' : aeval z p = 0 := by rw [aeval_def, ← eval_map]; exact hz
  have hre : z.re ≤ 0 := by
    by_contra hcon; exact hp z (not_le.1 hcon) hz'
  have key : ∀ g q : Polynomial ℝ, p = g * q → 0 < g.natDegree → (∀ k, 0 ≤ g.coeff k) → 0 < g.eval 1 → 0 ≤ p.coeff k := by
    intro g q hpq hgd hg hg1
    have hp0 : p ≠ 0 := by rintro rfl; simp at h0
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgd
    have hq0 : q ≠ 0 := by rintro rfl; simp at hpq; exact hp0 hpq
    have hdd : p.natDegree = g.natDegree + q.natDegree := by rw [hpq, natDegree_mul hg0 hq0]
    have hq := ih q.natDegree (by omega) q le_rfl (by
      intro w hw hw0
      apply hp w hw; rw [hpq, map_mul, hw0, mul_zero]) (by
      rw [hpq, eval_mul] at h1
      exact (mul_pos_iff_of_pos_left hg1).1 h1)
    rw [hpq, coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hg _) (hq _)
  by_cases him : z.im = 0
  · have hzr : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hroot : p.IsRoot z.re := by
      rw [hzr] at hz'
      have : aeval ((z.re : ℝ) : ℂ) p = ((p.eval z.re : ℝ) : ℂ) := by
        simpa using (aeval_algebraMap_apply ℂ z.re p)
      rw [this] at hz'
      exact_mod_cast hz'
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hroot
    refine key _ q hq (by simp) ?_ (by simp; linarith)
    intro k
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | omega | linarith
  · obtain ⟨q, hq⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero p hz' him
    have hd : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : Polynomial ℝ).natDegree = 2 := by compute_degree!
    refine key _ q hq (by rw [hd]; norm_num) ?_ ?_
    · intro k
      rw [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      have := sq_nonneg ‖z‖
      split_ifs <;> first | omega | nlinarith
    · simp; nlinarith [sq_nonneg ‖z‖]

open Polynomial in
noncomputable def pvD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Polynomial ℝ :=
  Matrix.det (Matrix.of fun i j => C (A i j) + X * C ((1 : Matrix (Fin n) (Fin n) ℝ) i j - A i j))

open Polynomial in
lemma pvD_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    (pvD A).eval r = (A + r • (1 - A)).det := by
  unfold pvD
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  simp

open Polynomial in
lemma pvD_natDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (pvD A).natDegree ≤ n := by
  unfold pvD
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ i : Fin n, 1 := by
        apply Finset.sum_le_sum; intro i _
        simp only [Matrix.of_apply]
        compute_degree
    _ = n := by simp

open Polynomial in
lemma pvD_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ x : Fin n → ℝ, ∑ i, (A.mulVec x i)^2 ≤ ∑ i, A.mulVec x i * x i) (k : ℕ) : 0 ≤ (pvD A).coeff k := by
  apply pv_hurwitz n _ (pvD_natDegree A) _ _ k
  · intro z hz h0
    have e : aeval z (pvD A) = (Matrix.of fun i j => (A i j : ℂ) + z * ((1 : Matrix (Fin n) (Fin n) ℂ) i j - (A i j : ℂ))).det := by
      unfold pvD
      rw [AlgHom.map_det]
      congr 1; ext i j
      by_cases hij : i = j
      · simp [Matrix.one_apply, hij]
      · simp [Matrix.one_apply, hij]; ring
    rw [e, ← Matrix.exists_mulVec_eq_zero_iff] at h0
    obtain ⟨v, hv0, hv⟩ := h0
    set x : Fin n → ℝ := fun i => (v i).re with hx
    set y : Fin n → ℝ := fun i => (v i).im with hy
    have hAv : ∀ i, ∑ j, (A i j : ℂ) * v j = (A.mulVec x i : ℂ) + (A.mulVec y i : ℂ) * Complex.I := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [mul_assoc, ← mul_add]
      congr 1
      exact (Complex.re_add_im (v j)).symm
    set a := A.mulVec x with ha
    set b := A.mulVec y with hb
    have heq : ∀ i, ((a i : ℂ) + (b i : ℂ) * Complex.I) + z * (v i - ((a i : ℂ) + (b i : ℂ) * Complex.I)) = 0 := by
      intro i
      have := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this, ← hAv]
      simp only [add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      simp [Matrix.one_apply]
    have hre : ∀ i, a i + z.re * (x i - a i) - z.im * (y i - b i) = 0 := by
      intro i
      have := congrArg Complex.re (heq i)
      simp at this; simp only [hx, hy]; linarith
    have him : ∀ i, b i + z.re * (y i - b i) + z.im * (x i - a i) = 0 := by
      intro i
      have := congrArg Complex.im (heq i)
      simp at this; simp only [hx, hy]; linarith
    have hterm : ∀ i, (a i * x i - a i^2) + (b i * y i - b i^2) = - z.re * ((x i - a i)^2 + (y i - b i)^2) := by
      intro i
      linear_combination (x i - a i) * hre i + (y i - b i) * him i
    have hsum : 0 ≤ ∑ i, (- z.re * ((x i - a i)^2 + (y i - b i)^2)) := by
      simp_rw [← hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have := h x; have := h y
      linarith
    rw [← Finset.mul_sum] at hsum
    have hs0 : ∑ i, ((x i - a i)^2 + (y i - b i)^2) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun i _ => by positivity)
      nlinarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at hs0
    apply hv0; ext i
    have h1 := hs0 i (Finset.mem_univ i)
    have h2 : x i - a i = 0 := by nlinarith [sq_nonneg (x i - a i), sq_nonneg (y i - b i)]
    have h3 : y i - b i = 0 := by nlinarith [sq_nonneg (x i - a i), sq_nonneg (y i - b i)]
    have h4 := hre i; have h5 := him i
    rw [h2, h3] at h4 h5
    apply Complex.ext
    · simp only [Pi.zero_apply, Complex.zero_re]; change x i = 0; linarith
    · simp only [Pi.zero_apply, Complex.zero_im]; change y i = 0; linarith
  · rw [pvD_eval]; simp

open Polynomial MeasureTheory in
lemma pvD_meas {α : Type*} [MeasurableSpace α] {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, Measurable fun x => A x i j) (k : ℕ) : Measurable fun x => (pvD (A x)).coeff k := by
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → α → Polynomial ℝ), (∀ i k, Measurable fun x => (f i x).coeff k) →
      ∀ k, Measurable fun x => (∏ i ∈ s, f i x).coeff k := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => intro k; simp
    | insert a s ha ih =>
      intro k
      simp_rw [Finset.prod_insert ha, coeff_mul]
      exact Finset.measurable_sum _ fun i _ => (hf _ _).mul (ih _)
  unfold pvD
  simp_rw [Matrix.det_apply, finsetSum_coeff, coeff_smul]
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.const_smul (hprod Finset.univ (fun i x => (Matrix.of fun i j => C (A x i j) + X * C ((1 : Matrix (Fin n) (Fin n) ℝ) i j - A x i j)) (σ i) i) ?_ k) _
  intro i k
  simp only [Matrix.of_apply, coeff_add, coeff_C]
  refine Measurable.add ?_ ?_
  · split_ifs
    · exact hA _ _
    · exact measurable_const
  · rcases k with _ | k
    · simp
    · simp only [coeff_X_mul, coeff_C]
      split_ifs
      · exact measurable_const.sub (hA _ _)
      · exact measurable_const

lemma pv_ball_pos (d : ℕ) : 0 < ballVolume d := by
  unfold ballVolume
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' (isCompact_closedBall _ _).measure_lt_top.ne

open MeasureTheory in
lemma pv_lip_null {d : ℕ} (T : E d → E d) (C : NNReal) (hT : LipschitzWith C T) (N : Set (E d))
    (hN : volume N = 0) : volume (T '' N) = 0 := by
  haveI : (Measure.hausdorffMeasure (Module.finrank ℝ (E d)) : Measure (E d)).IsAddHaarMeasure := inferInstance
  have h1 : (Measure.hausdorffMeasure (Module.finrank ℝ (E d)) : Measure (E d)) ≪ volume := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h2 : volume ≪ (Measure.hausdorffMeasure (Module.finrank ℝ (E d)) : Measure (E d)) := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  apply h2
  have := hT.hausdorffMeasure_image_le (d := (Module.finrank ℝ (E d) : ℝ)) (by positivity) N
  rw [h1 hN, mul_zero] at this
  exact le_antisymm this bot_le

lemma pv_proj {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P) (hconv : Convex ℝ P) :
    ∃ p : E d → E d, (∀ x, p x ∈ P) ∧ (∀ x, Metric.infDist x P = ‖x - p x‖) ∧
      (∀ x, ∀ w ∈ P, inner ℝ (x - p x) (w - p x) ≤ 0) := by
  have h : ∀ x : E d, ∃ y ∈ P, Metric.infDist x P = ‖x - y‖ ∧ ∀ w ∈ P, inner ℝ (x - y) (w - y) ≤ 0 := by
    intro x
    obtain ⟨y, hy, h⟩ := hc.exists_infDist_eq_dist hne x
    refine ⟨y, hy, by rw [h, dist_eq_norm], ?_⟩
    rw [← norm_eq_iInf_iff_real_inner_le_zero hconv hy, ← dist_eq_norm, ← h, Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
  choose p h1 h2 h3 using h
  exact ⟨p, h1, h2, h3⟩

lemma pv_firm {d : ℕ} (P : Set (E d)) (p : E d → E d) (h1 : ∀ x, p x ∈ P)
    (h3 : ∀ x, ∀ w ∈ P, inner ℝ (x - p x) (w - p x) ≤ 0) (x y : E d) :
    ‖p x - p y‖^2 ≤ inner ℝ (p x - p y) (x - y) := by
  have a := h3 x (p y) (h1 y)
  have b := h3 y (p x) (h1 x)
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right] at a b ⊢
  linarith [real_inner_comm (p x) x, real_inner_comm (p y) y, real_inner_comm (p x) y, real_inner_comm (p y) x, real_inner_comm (p x) (p y)]

lemma pv_uniq {d : ℕ} (P : Set (E d)) (p : E d → E d) (h1 : ∀ x, p x ∈ P)
    (h3 : ∀ x, ∀ w ∈ P, inner ℝ (x - p x) (w - p x) ≤ 0) (x y : E d) (hy : y ∈ P)
    (h : ∀ w ∈ P, inner ℝ (x - y) (w - y) ≤ 0) : p x = y := by
  have a := h3 x y hy
  have b := h (p x) (h1 x)
  have : ‖p x - y‖^2 ≤ 0 := by
    have e : ‖p x - y‖^2 = inner ℝ (x - p x) (y - p x) + inner ℝ (x - y) (p x - y) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]; ring
    linarith
  have : ‖p x - y‖ = 0 := by nlinarith [norm_nonneg (p x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma pv_firm_deriv {d : ℕ} (p : E d → E d) (hf : ∀ x y, ‖p x - p y‖^2 ≤ inner ℝ (p x - p y) (x - y))
    (x : E d) (A : E d →L[ℝ] E d) (hA : HasFDerivAt p A x) (v : E d) : ‖A v‖^2 ≤ inner ℝ (A v) v := by
  have h := hA.hasLineDerivAt v
  have h2 := h.tendsto_slope_zero
  have h3 := (h2.norm.pow 2)
  have h4 := h2.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
  refine le_of_tendsto_of_tendsto h3 h4 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := hf (x + t • v) x
  have ht' : t ≠ 0 := ht
  rw [add_sub_cancel_left, inner_smul_right] at this
  rw [norm_smul, mul_pow, inner_smul_left, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs]
  simp only [RCLike.conj_to_real]
  calc _ ≤ (t^2)⁻¹ * (t * inner ℝ (p (x + t • v) - p x) v) := by gcongr
    _ = _ := by field_simp

open MeasureTheory in
lemma pv_steiner_vol {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P)
    (hconv : Convex ℝ P) : ∃ q : ℕ → ℝ, (∀ k, 0 ≤ q k) ∧ ∀ r : ℝ, 0 < r →
      (volume (Metric.cthickening r P)).toReal = ∑ k ∈ Finset.range (d+1), q k * r^k := by
  obtain ⟨p, h1, h2, h3⟩ := pv_proj P hne hc hconv
  have hfirm := pv_firm P p h1 h3
  have hplip : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have a := hfirm x y
    have b := real_inner_le_norm (p x - p y) (x - y)
    rcases (norm_nonneg (p x - p y)).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by nlinarith) h
  have hmem : ∀ r : ℝ, 0 < r → ∀ x, x ∈ Metric.cthickening r P ↔ ‖x - p x‖ ≤ r := by
    intro r hr x
    rw [← h2, Metric.mem_cthickening_iff, Metric.infDist, ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hne) hr.le]
  let S := Metric.cthickening 1 P
  have hSc : IsCompact S := hc.cthickening
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  let M : E d → Matrix (Fin d) (Fin d) ℝ := fun x => LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ p x : E d →ₗ[ℝ] E d)
  have hMe : ∀ x i j, M x i j = (fderiv ℝ p x (EuclideanSpace.basisFun (Fin d) ℝ j)) i := by
    intro x i j
    simp [M, LinearMap.toMatrix_apply]
  have hMm : ∀ i j, Measurable fun x => M x i j := by
    intro i j
    simp_rw [hMe]
    have := measurable_fderiv_apply_const ℝ p (EuclideanSpace.basisFun (Fin d) ℝ j)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp this
  have hqm := pvD_meas M hMm
  have hdiff : ∀ᵐ x : E d, DifferentiableAt ℝ p x := hplip.ae_differentiableAt
  have hnn : ∀ x, DifferentiableAt ℝ p x → ∀ k, 0 ≤ (pvD (M x)).coeff k := by
    intro x hx
    apply pvD_nonneg
    intro v
    have h := pv_firm_deriv p hfirm x _ hx.hasFDerivAt (WithLp.toLp 2 v)
    have e : ∀ i, (M x).mulVec v i = (fderiv ℝ p x (WithLp.toLp 2 v)) i := by
      intro i
      have := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ p x : E d →ₗ[ℝ] E d) (WithLp.toLp 2 v)
      have e0 : ⇑((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr (WithLp.toLp 2 v)) = v := by ext j; simp
      rw [e0] at this
      refine (congrFun this i).trans ?_
      simp
    simp_rw [e]
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real] at h
    refine h.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro i _; ring
  have hsum1 : ∀ x r, (pvD (M x)).eval r = ∑ k ∈ Finset.range (d+1), (pvD (M x)).coeff k * r^k := by
    intro x r
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (pvD_natDegree _)) r
  have hle : ∀ x, DifferentiableAt ℝ p x → ∀ k ∈ Finset.range (d+1), (pvD (M x)).coeff k ≤ 1 := by
    intro x hx k hk
    have h := hsum1 x 1
    rw [pvD_eval] at h
    simp only [one_smul, add_sub_cancel, Matrix.det_one, one_pow, mul_one] at h
    rw [h]
    exact Finset.single_le_sum (f := fun k => (pvD (M x)).coeff k) (fun j _ => hnn x hx j) hk
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hSc.measure_lt_top⟩
  have hint : ∀ k ∈ Finset.range (d+1), Integrable (fun x => (pvD (M x)).coeff k) (volume.restrict S) := by
    intro k hk
    refine (integrable_const (1:ℝ)).mono' (hqm k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hdiff] with x hx
    rw [Real.norm_of_nonneg (hnn x hx k)]
    exact hle x hx k hk
  refine ⟨fun k => ∫ x in S, (pvD (M x)).coeff k, fun k => ?_, ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae hdiff] with x hx
    exact hnn x hx k
  intro r hr
  let T : E d → E d := fun x => p x + r • (x - p x)
  have hpT : ∀ x, p (T x) = p x := by
    intro x
    apply pv_uniq P p h1 h3 _ _ (h1 x)
    intro w hw
    simp only [T, add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (h3 x w hw)
  have hTinj : Function.Injective T := by
    intro x y hxy
    have e : p x = p y := by rw [← hpT x, ← hpT y, hxy]
    have e2 : p x + r • (x - p x) = p y + r • (y - p y) := hxy
    rw [e] at e2
    have e3 := smul_right_injective (E d) hr.ne' (add_left_cancel e2)
    exact sub_left_injective e3
  have hTim : T '' S = Metric.cthickening r P := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hmem r hr, hpT]
      have := (hmem 1 one_pos x).1 hx
      simp only [T, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    · intro hy
      have hy' := (hmem r hr y).1 hy
      have hpx : p (p y + r⁻¹ • (y - p y)) = p y := by
        apply pv_uniq P p h1 h3 _ _ (h1 y)
        intro w hw
        simp only [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h3 y w hw)
      refine ⟨p y + r⁻¹ • (y - p y), ?_, ?_⟩
      · refine (hmem 1 one_pos _).2 ?_
        rw [hpx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr]
        linarith
      · simp only [T, hpx, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
  obtain ⟨CT, hCT⟩ : ∃ C, LipschitzWith C T :=
    ⟨_, hplip.add ((lipschitzWith_smul r).comp (LipschitzWith.id.sub hplip))⟩
  let N := {x : E d | ¬ DifferentiableAt ℝ p x}
  have hN0 : volume N = 0 := hdiff
  have hNm : MeasurableSet N := (measurableSet_of_differentiableAt ℝ p).compl
  have hv1 : volume (T '' S) = volume (T '' (S \ N)) := by
    apply le_antisymm
    · have : T '' S ⊆ T '' (S \ N) ∪ T '' N := by
        rw [← Set.image_union]; apply Set.image_mono; intro x hx
        by_cases hxN : x ∈ N
        · exact Or.inr hxN
        · exact Or.inl ⟨hx, hxN⟩
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      rw [pv_lip_null T CT hCT N hN0, add_zero]
    · exact measure_mono (Set.image_mono Set.diff_subset)
  let T' : E d → E d →L[ℝ] E d := fun x => fderiv ℝ p x + r • (ContinuousLinearMap.id ℝ (E d) - fderiv ℝ p x)
  have hdet : ∀ x, (T' x).det = (pvD (M x)).eval r := by
    intro x
    rw [pvD_eval, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
    congr 1
    simp only [T', M, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sub, map_add, map_smul, map_sub]
    congr 3
    exact LinearMap.toMatrix_id _
  have hv2 := lintegral_abs_det_fderiv_eq_addHaar_image volume (hSm.diff hNm) (f := T) (f' := T') (by
    intro x hx
    have hx' : DifferentiableAt ℝ p x := not_not.1 hx.2
    exact (hx'.hasFDerivAt.add (((hasFDerivAt_id x).sub hx'.hasFDerivAt).const_smul r)).hasFDerivWithinAt) hTinj.injOn
  rw [← hTim, hv1, ← hv2]
  have hSN : volume.restrict (S \ N) = volume.restrict S := by
    apply Measure.restrict_congr_set
    exact diff_null_ae_eq_self hN0
  rw [hSN]
  have hpoly : ∫⁻ x in S, ENNReal.ofReal |(T' x).det| = ENNReal.ofReal (∫ x in S, ∑ k ∈ Finset.range (d+1), (pvD (M x)).coeff k * r^k) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun k hk => (hint k hk).mul_const _)]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hdiff] with x hx
      rw [hdet, hsum1, abs_of_nonneg]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hnn x hx k) (by positivity)
    · filter_upwards [ae_restrict_of_ae hdiff] with x hx
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hnn x hx k) (by positivity)
  rw [hpoly, ENNReal.toReal_ofReal, integral_finsetSum _ (fun k hk => (hint k hk).mul_const _)]
  · simp_rw [integral_mul_const]
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae hdiff] with x hx
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hnn x hx k) (by positivity)

lemma pv_parallel {d : ℕ} (P : Set (E d)) (hc : IsCompact P) (r : ℝ) (hr : 0 ≤ r) :
    parallelBody P r = Metric.cthickening r P := by
  rw [hc.cthickening_eq_biUnion_closedBall hr]
  ext x; simp [parallelBody, dist_eq_norm]

open MeasureTheory in
lemma pv_steiner_exists {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P)
    (hconv : Convex ℝ P) : ∃ a : Fin (d+1) → ℝ, SteinerCoefficients P a ∧ ∀ j, 0 ≤ a j := by
  obtain ⟨q, hq0, hq⟩ := pv_steiner_vol P hne hc hconv
  refine ⟨fun j => q (d - j.val) / ballVolume (d - j.val), ?_, fun j => div_nonneg (hq0 _) (pv_ball_pos _).le⟩
  have hsum : ∀ r : ℝ, ∑ j : Fin (d+1), ballVolume (d-j.val)*(q (d - j.val) / ballVolume (d - j.val))*r^(d-j.val)
      = ∑ k ∈ Finset.range (d+1), q k * r^k := by
    intro r
    rw [Finset.sum_range, ← Equiv.sum_comp Fin.revPerm]
    apply Finset.sum_congr rfl
    intro j _
    have : d - (Fin.revPerm j).val = j.val := by have := j.2; simp [Fin.val_rev]; omega
    rw [mul_div_cancel₀ _ (pv_ball_pos _).ne', this]
  intro r hr
  rw [hsum, pv_parallel P hc r hr]
  rcases hr.eq_or_lt with rfl | hr
  · have t1 : Filter.Tendsto (fun r => (volume (Metric.cthickening r P)).toReal) (nhdsWithin 0 (Set.Ioi 0)) (nhds (volume P).toReal) :=
      ((ENNReal.tendsto_toReal hc.measure_lt_top.ne).comp (tendsto_measure_cthickening_of_isCompact hc)).mono_left nhdsWithin_le_nhds
    have t2 : Filter.Tendsto (fun r : ℝ => ∑ k ∈ Finset.range (d+1), q k * r^k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ k ∈ Finset.range (d+1), q k * (0:ℝ)^k)) := by
      have : Continuous (fun r : ℝ => ∑ k ∈ Finset.range (d+1), q k * r^k) := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Metric.cthickening_zero, hc.isClosed.closure_eq]
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hq r hr).symm
  · exact hq r hr

open Polynomial in
lemma pv_steiner_unique {d : ℕ} (P : Set (E d))
    (a b : Fin (d+1) → ℝ) (ha : SteinerCoefficients P a) (hb : SteinerCoefficients P b) :
    a = b := by
  let q : (Fin (d+1) → ℝ) → Polynomial ℝ := fun a => ∑ j : Fin (d+1), C (ballVolume (d-j.val) * a j) * X^(d-j.val)
  have hq : ∀ a r, (q a).eval r = ∑ j : Fin (d+1), ballVolume (d-j.val)*a j*r^(d-j.val) := by
    intro a r; simp [q, eval_finsetSum]
  have h : q a = q b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ici_infinite (0:ℝ)).mono
    intro r hr
    show (q a).eval r = (q b).eval r
    rw [hq, hq, ← ha r hr, ← hb r hr]
  have hco : ∀ (a : Fin (d+1) → ℝ) (i : Fin (d+1)), (q a).coeff (d - i.val) = ballVolume (d-i.val) * a i := by
    intro a i
    simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have : d - i.val ≠ d - j.val := by
        intro h; apply hj; ext; have := i.2; have := j.2; omega
      simp [this]
    · simp
  ext i
  have := hco a i
  rw [h, hco b i] at this
  exact (mul_left_cancel₀ (pv_ball_pos _).ne' this).symm

open MeasureTheory in
lemma pv_kappa (m : ℕ) : ballVolume m = Real.sqrt Real.pi ^ m / Real.Gamma ((m:ℝ)/2+1) := by
  unfold ballVolume
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Metric.closedBall (0 : E 0) 1 = Set.univ := by ext x; simp [Subsingleton.elim x 0]
    rw [this]
    have h := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h
    rw [h, volume_pi, Measure.pi_of_empty _ 0]
    simp
  · haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [EuclideanSpace.volume_closedBall]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal]
    have : 0 < Real.Gamma ((m:ℝ)/2+1) := Real.Gamma_pos_of_pos (by positivity)
    positivity

open MeasureTheory in
lemma pv_moment (l : ℝ) (hl : 0 < l) (m : ℕ) :
    IntegrableOn (fun r : ℝ => r^m * (l^2 * r * Real.exp (-(l*r)^2/2))) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0:ℝ), r^m * (l^2 * r * Real.exp (-(l*r)^2/2)) = (Real.sqrt 2 / l)^m * Real.Gamma ((m:ℝ)/2+1) := by
  have hb : 0 < l^2/2 := by positivity
  have hm0 : (0:ℝ) ≤ m := by positivity
  have e : ∀ r ∈ Set.Ioi (0:ℝ), r^m * (l^2 * r * Real.exp (-(l*r)^2/2)) = l^2 * (r^((m:ℝ)+1) * Real.exp (-(l^2/2) * r^(2:ℝ))) := by
    intro r hr
    have hr' : 0 < r := hr
    rw [Real.rpow_add hr', Real.rpow_natCast, Real.rpow_one, Real.rpow_two]
    have : -(l*r)^2/2 = -(l^2/2) * r^2 := by ring
    rw [this]; ring
  constructor
  · have h := (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (m:ℝ)+1) (by linarith)).const_mul (l^2)
    refine IntegrableOn.congr_fun h (fun r hr => ?_) measurableSet_Ioi
    rw [e r hr, Real.rpow_two]
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) hb]
    have e1 : ((m:ℝ)+1+1)/2 = (m:ℝ)/2+1 := by ring
    have e2 : -((m:ℝ)+1+1)/2 = -((m:ℝ)/2) + (-1) := by ring
    rw [e1, e2, Real.rpow_add hb, Real.rpow_neg_one]
    have e3 : (l^2/2)^(-((m:ℝ)/2)) = (Real.sqrt 2 / l)^m := by
      have : l^2/2 = (Real.sqrt 2 / l)^(-2:ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num), inv_div]
      rw [this, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      congr 1; ring
    rw [e3]
    field_simp

open MeasureTheory in
lemma pv_tail (l : ℝ) (hl : 0 < l) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∫⁻ r in Set.Ioi (0:ℝ), (Set.Ici ρ).indicator (fun r => ENNReal.ofReal (l^2 * r * Real.exp (-(l*r)^2/2))) r
     = ENNReal.ofReal (Real.exp (-(l*ρ)^2/2)) := by
  let g : ℝ → ℝ := fun r => -Real.exp (-(l*r)^2/2)
  have hd : ∀ x ∈ Set.Ioi ρ, HasDerivAt g (l^2 * x * Real.exp (-(l*x)^2/2)) x := by
    intro x _
    have h0 : HasDerivAt (fun r : ℝ => l*r) l x := by simpa using (hasDerivAt_id x).const_mul l
    have h1 : HasDerivAt (fun r : ℝ => -(l*r)^2/2) (-(l^2*x)) x :=
      (((h0.pow 2).neg).div_const 2).congr_deriv (by first | ring | (norm_num; ring) | (simp; ring))
    exact h1.exp.neg.congr_deriv (by ring)
  have hcg : ContinuousWithinAt g (Set.Ici ρ) ρ := by
    apply Continuous.continuousWithinAt; fun_prop
  have hnn : ∀ x ∈ Set.Ioi ρ, 0 ≤ l^2 * x * Real.exp (-(l*x)^2/2) := by
    intro x hx
    have : 0 < x := lt_of_le_of_lt hρ hx
    positivity
  have ht : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun r : ℝ => (l*r)^2/2) Filter.atTop Filter.atTop :=
      ((Filter.tendsto_pow_atTop two_ne_zero).comp (Filter.tendsto_id.const_mul_atTop hl)).atTop_div_const two_pos
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).neg
    simp only [neg_zero] at h2
    refine h2.congr fun r => ?_
    simp only [g, Function.comp, neg_div]
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg hcg hd hnn ht
  have h2 := integrableOn_Ioi_deriv_of_nonneg hcg hd hnn ht
  have h3 := ofReal_integral_eq_lintegral_ofReal h2 (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx using hnn x hx)
  rw [h1] at h3
  simp only [g, zero_sub, neg_neg] at h3
  rw [h3, setLIntegral_indicator measurableSet_Ici]
  apply le_antisymm
  · rw [setLIntegral_congr (Ioi_ae_eq_Ici (a := ρ) (μ := volume))]
    exact lintegral_mono_set Set.inter_subset_left
  · apply lintegral_mono_set
    intro x hx
    have hx' : ρ < x := hx
    exact ⟨Set.mem_Ici.2 hx'.le, Set.mem_Ioi.2 (lt_of_le_of_lt hρ hx')⟩

open MeasureTheory in
open scoped Pointwise in
lemma pv_wills {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P)
    (a : Fin (d+1) → ℝ) (ha : SteinerCoefficients P a) (l : ℝ) (hl : 0 < l) :
    pvW (l • P) = ∑ j : Fin (d+1), a j * (l / Real.sqrt (2*Real.pi))^j.val := by
  set s := Real.sqrt (2*Real.pi) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hρc : Continuous (fun x : E d => Metric.infDist x P) := Metric.continuous_infDist_pt P
  have hA : pvW (l • P) = (2*Real.pi)^(-(d:ℝ)/2) * (l^d * ∫ x : E d, Real.exp (-(l * Metric.infDist x P)^2/2)) := by
    unfold pvW
    rw [integral_const_mul]
    congr 1
    have h := Measure.integral_comp_smul (volume : Measure (E d)) (fun x => Real.exp (-(Metric.infDist x (l • P))^2/2)) l
    simp_rw [infDist_smul₀ hl.ne', Real.norm_of_nonneg hl.le] at h
    rw [h, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  let k : ℝ → ℝ := fun r => l^2 * r * Real.exp (-(l*r)^2/2)
  have hkc : Continuous k := by fun_prop
  have hB1 : ∫⁻ x : E d, ENNReal.ofReal (Real.exp (-(l * Metric.infDist x P)^2/2)) =
      ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (∑ j : Fin (d+1), ballVolume (d-j.val)*a j*(r^(d-j.val) * k r)) := by
    have e1 : ∀ x : E d, ENNReal.ofReal (Real.exp (-(l * Metric.infDist x P)^2/2)) =
        ∫⁻ r in Set.Ioi (0:ℝ), (Set.Ici (Metric.infDist x P)).indicator (fun r => ENNReal.ofReal (k r)) r :=
      fun x => (pv_tail l hl _ Metric.infDist_nonneg).symm
    simp_rw [e1]
    have hmS : MeasurableSet {p : E d × ℝ | Metric.infDist p.1 P ≤ p.2} :=
      measurableSet_le (hρc.measurable.comp measurable_fst) measurable_snd
    rw [lintegral_lintegral_swap]
    · apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr0 : 0 < r := hr
      have e2 : ∀ x : E d, (Set.Ici (Metric.infDist x P)).indicator (fun r => ENNReal.ofReal (k r)) r
          = (parallelBody P r).indicator (fun _ => ENNReal.ofReal (k r)) x := by
        intro x
        have hiff : r ∈ Set.Ici (Metric.infDist x P) ↔ x ∈ parallelBody P r := by
          rw [pv_parallel P hc r hr0.le, Metric.mem_cthickening_iff, Metric.infDist, Set.mem_Ici, ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hne) hr0.le]
        by_cases hx : x ∈ parallelBody P r
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.1 h))]
      have hpm : MeasurableSet (parallelBody P r) := by
        rw [pv_parallel P hc r hr0.le]; exact Metric.isClosed_cthickening.measurableSet
      have hfin : volume (parallelBody P r) ≠ ⊤ := by
        rw [pv_parallel P hc r hr0.le]; exact hc.cthickening.measure_lt_top.ne
      have hk0 : 0 ≤ k r := by positivity
      dsimp only
      simp_rw [e2]
      rw [lintegral_indicator hpm, setLIntegral_const, ← ENNReal.ofReal_toReal hfin, ha r hr0.le, ← ENNReal.ofReal_mul hk0]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    · have : (Function.uncurry fun (x : E d) (r : ℝ) => (Set.Ici (Metric.infDist x P)).indicator (fun r => ENNReal.ofReal (k r)) r)
          = {p : E d × ℝ | Metric.infDist p.1 P ≤ p.2}.indicator (fun p => ENNReal.ofReal (k p.2)) := by
        ext ⟨x, r⟩
        simp only [Function.uncurry, Set.indicator, Set.mem_Ici, Set.mem_setOf_eq]
      rw [this]
      exact ((hkc.measurable.comp measurable_snd).ennreal_ofReal.indicator hmS).aemeasurable
  have hmom := pv_moment l hl
  have hintj : ∀ j ∈ (Finset.univ : Finset (Fin (d+1))), Integrable (fun r => ballVolume (d-j.val)*a j*(r^(d-j.val) * k r)) (volume.restrict (Set.Ioi 0)) :=
    fun j _ => (hmom (d-j.val)).1.const_mul _
  have hB2 : ∫ x : E d, Real.exp (-(l * Metric.infDist x P)^2/2) = ∫ r in Set.Ioi (0:ℝ), ∑ j : Fin (d+1), ballVolume (d-j.val)*a j*(r^(d-j.val) * k r) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop), hB1,
      integral_eq_lintegral_of_nonneg_ae _ (integrable_finsetSum _ hintj).aestronglyMeasurable]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hk0 : 0 ≤ k r := by positivity
    have : ∑ j : Fin (d+1), ballVolume (d-j.val)*a j*(r^(d-j.val) * k r) = (volume (parallelBody P r)).toReal * k r := by
      rw [ha r hr0.le, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    simp only [Pi.zero_apply]
    rw [this]
    exact mul_nonneg ENNReal.toReal_nonneg hk0
  rw [hA, hB2, integral_finsetSum _ hintj]
  have e4 : (2*Real.pi)^(-(d:ℝ)/2) = (s^d)⁻¹ := by
    rw [hs, neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  rw [e4, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, (hmom _).2, pv_kappa]
  have hG : Real.Gamma (((d - j.val : ℕ):ℝ)/2+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hss : s = Real.sqrt 2 * Real.sqrt Real.pi := by rw [hs, Real.sqrt_mul (by norm_num)]
  have e5 : Real.sqrt Real.pi ^ (d-j.val) / Real.Gamma (((d - j.val : ℕ):ℝ)/2+1) * a j * ((Real.sqrt 2 / l)^(d-j.val) * Real.Gamma (((d - j.val : ℕ):ℝ)/2+1))
      = a j * (s/l)^(d-j.val) := by
    rw [hss, div_pow, div_pow, mul_pow]; field_simp
  rw [e5]
  have e6 : s^d = s^(d-j.val) * s^j.val := by rw [← pow_add]; congr 1; have := j.2; omega
  have e7 : l^d = l^(d-j.val) * l^j.val := by rw [← pow_add]; congr 1; have := j.2; omega
  rw [e6, e7, div_pow, div_pow]
  field_simp

open MeasureTheory in
open scoped Pointwise in
lemma pv_bm1_compact (A B : Set ℝ) (hA : IsCompact A) (hB : IsCompact B) (hAn : A.Nonempty) (hBn : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a, ha, ha'⟩ := hA.exists_isGreatest hAn
  obtain ⟨b, hb, hb'⟩ := hB.exists_isLeast hBn
  have h1 : (fun x => x + b) '' A ∪ (fun x => a + x) '' B ⊆ A + B := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Set.add_mem_add hx hb
    · exact Set.add_mem_add ha hx
  have h2 : volume ((fun x => x + b) '' A ∩ (fun x => a + x) '' B) = 0 := by
    apply measure_mono_null (t := {a + b}) _ (by simp)
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
    have := ha' hx; have := hb' hy
    simp only [Set.mem_singleton_iff] at *
    linarith
  have hmB : MeasurableSet ((fun x => a + x) '' B) := (hB.image (by fun_prop)).measurableSet
  have h3 := measure_union_add_inter (μ := volume) ((fun x => x + b) '' A) hmB
  rw [h2, add_zero] at h3
  have e1 : volume ((fun x => x + b) '' A) = volume A := by simp
  have e2 : volume ((fun x => a + x) '' B) = volume B := by simp
  rw [← e1, ← e2, ← h3]
  exact measure_mono h1

open MeasureTheory in
open scoped Pointwise in
lemma pv_bm1 (A B C : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (h : ∀ x ∈ A, ∀ y ∈ B, (1-θ)*x + θ*y ∈ C) :
    ENNReal.ofReal (1-θ) * volume A + ENNReal.ofReal θ * volume B ≤ volume C := by
  have hθ : 0 < 1 - θ := by linarith
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  have key : ∀ A' ⊆ A, IsCompact A' → ∀ B' ⊆ B, IsCompact B' →
      ENNReal.ofReal (1-θ) * volume A' + ENNReal.ofReal θ * volume B' ≤ volume C := by
    intro A' hA' hAc B' hB' hBc
    have hs : ∀ (c : ℝ) (hc : 0 < c) (S : Set ℝ), ENNReal.ofReal c * volume S = volume (c • S) := by
      intro c hc S
      rw [Measure.addHaar_smul]; simp [abs_of_pos hc]
    have h2 := pv_bm1_compact ((1-θ) • (insert a A')) (θ • (insert b B')) ((hAc.insert a).smul _) ((hBc.insert b).smul _)
      (Set.insert_nonempty _ _).smul_set (Set.insert_nonempty _ _).smul_set
    rw [hs _ hθ, hs _ h0]
    refine le_trans (add_le_add (measure_mono (Set.smul_set_mono (Set.subset_insert _ _))) (measure_mono (Set.smul_set_mono (Set.subset_insert _ _)))) (h2.trans (measure_mono ?_))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact h x (Set.insert_subset ha hA' hx) y (Set.insert_subset hb hB' hy)
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup, iSup_and']
  exact ENNReal.biSup_add_biSup_le' ⟨∅, Set.empty_subset _, isCompact_empty⟩ ⟨∅, Set.empty_subset _, isCompact_empty⟩
    (fun A' h B' h' => key A' h.1 h.2 B' h'.1 h'.2)

lemma pv_amgm (X Y : ENNReal) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    X^(1-θ) * Y^θ ≤ ENNReal.ofReal (1-θ) * X + ENNReal.ofReal θ * Y := by
  have hθ : 0 < 1 - θ := by linarith
  by_cases hX : X = ⊤
  · subst hX
    rw [ENNReal.mul_top (by simpa using hθ), top_add]; exact le_top
  by_cases hY : Y = ⊤
  · subst hY
    rw [ENNReal.mul_top (by simpa using h0), add_top]; exact le_top
  lift X to NNReal using hX
  lift Y to NNReal using hY
  have h := NNReal.geom_mean_le_arith_mean2_weighted (Real.toNNReal (1-θ)) (Real.toNNReal θ) X Y (by
    rw [← Real.toNNReal_add hθ.le h0.le]; simp)
  rw [Real.coe_toNNReal _ hθ.le, Real.coe_toNNReal _ h0.le] at h
  rw [← ENNReal.coe_rpow_of_nonneg _ hθ.le, ← ENNReal.coe_rpow_of_nonneg _ h0.le]
  unfold ENNReal.ofReal
  exact_mod_cast h

open MeasureTheory in
lemma pv_pl1_bdd (f g h : ℝ → ENNReal) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hfb : ⨆ x, f x ≠ ⊤) (hgb : ⨆ x, g x ≠ ⊤)
    (H : ∀ x y, f x ^ (1-θ) * g y ^ θ ≤ h ((1-θ)*x + θ*y)) :
    (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  have hθ : 0 < 1 - θ := by linarith
  set a := ⨆ x, f x with ha
  set b := ⨆ x, g x with hb
  have hfa : ∀ x, f x ≤ a := fun x => le_iSup f x
  have hgb' : ∀ x, g x ≤ b := fun x => le_iSup g x
  rcases eq_or_ne a 0 with ha0 | ha0
  · have : ∀ x, f x = 0 := fun x => le_antisymm (ha0 ▸ hfa x) bot_le
    simp [this, ENNReal.zero_rpow_of_pos hθ]
  rcases eq_or_ne b 0 with hb0 | hb0
  · have : ∀ x, g x = 0 := fun x => le_antisymm (hb0 ▸ hgb' x) bot_le
    simp [this, ENNReal.zero_rpow_of_pos h0]
  set m := a^(1-θ) * b^θ with hm
  have hm0 : m ≠ 0 := by
    rw [hm]; exact mul_ne_zero (by simp [ENNReal.rpow_eq_zero_iff, ha0, hfb]) (by simp [ENNReal.rpow_eq_zero_iff, hb0, hgb])
  have hmt : m ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ.le hfb) (ENNReal.rpow_ne_top_of_nonneg h0.le hgb)
  let F : ℝ → ℝ := fun x => (f x / a).toReal
  let G : ℝ → ℝ := fun x => (g x / b).toReal
  let K : ℝ → ℝ := fun x => (min 1 (h x / m)).toReal
  have hF1 : ∀ x, f x / a ≤ 1 := fun x => ENNReal.div_le_of_le_mul (by simpa using hfa x)
  have hG1 : ∀ x, g x / b ≤ 1 := fun x => ENNReal.div_le_of_le_mul (by simpa using hgb' x)
  have hFm : Measurable F := (hf.div_const a).ennreal_toReal
  have hGm : Measurable G := (hg.div_const b).ennreal_toReal
  have hKm : Measurable K := (measurable_const.min (hh.div_const m)).ennreal_toReal
  have eF : ∫⁻ x, f x = a * ∫⁻ x, ENNReal.ofReal (F x) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    congr 1; ext x
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hF1 x)), ENNReal.mul_div_cancel ha0 hfb]
  have eG : ∫⁻ x, g x = b * ∫⁻ x, ENNReal.ofReal (G x) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    congr 1; ext x
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hG1 x)), ENNReal.mul_div_cancel hb0 hgb]
  have eK : m * ∫⁻ x, ENNReal.ofReal (K x) ≤ ∫⁻ x, h x := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_mono
    intro x
    change m * ENNReal.ofReal (min 1 (h x / m)).toReal ≤ h x
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))]
    calc m * min 1 (h x / m) ≤ m * (h x / m) := by gcongr; exact min_le_right _ _
      _ = h x := ENNReal.mul_div_cancel hm0 hmt
  have main : (ENNReal.ofReal (1-θ) * ∫⁻ x, ENNReal.ofReal (F x)) + (ENNReal.ofReal θ * ∫⁻ x, ENNReal.ofReal (G x))
      ≤ ∫⁻ x, ENNReal.ofReal (K x) := by
    rw [lintegral_eq_lintegral_meas_lt (f := F) volume (ae_of_all _ fun x => ENNReal.toReal_nonneg) hFm.aemeasurable,
      lintegral_eq_lintegral_meas_lt (f := G) volume (ae_of_all _ fun x => ENNReal.toReal_nonneg) hGm.aemeasurable,
      lintegral_eq_lintegral_meas_lt (f := K) volume (ae_of_all _ fun x => ENNReal.toReal_nonneg) hKm.aemeasurable]
    have mF : Measurable (fun t : ℝ => volume {x | t < F x}) :=
      Antitone.measurable (fun s t hst => measure_mono (fun x hx => lt_of_le_of_lt hst hx))
    have mG : Measurable (fun t : ℝ => volume {x | t < G x}) :=
      Antitone.measurable (fun s t hst => measure_mono (fun x hx => lt_of_le_of_lt hst hx))
    rw [← lintegral_const_mul _ mF, ← lintegral_const_mul _ mG, ← lintegral_add_left (mF.const_mul _)]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hofr : ENNReal.ofReal t < 1 := by simpa using ht1
      have hlt : ∀ (φ : ℝ → ENNReal) (s : ENNReal), s ≠ 0 → s ≠ ⊤ → ∀ x, φ x ≤ s →
          (t < (φ x / s).toReal ↔ ENNReal.ofReal t * s < φ x) := by
        intro φ s hs0 hst x hx
        have : φ x / s ≠ ⊤ := ENNReal.div_ne_top (ne_top_of_le_ne_top hst hx) hs0
        rw [← ENNReal.ofReal_lt_iff_lt_toReal ht0.le this, ENNReal.lt_div_iff_mul_lt (Or.inl hs0) (Or.inl hst)]
      have hne : ∀ (φ : ℝ → ENNReal), (⨆ x, φ x) ≠ 0 → (⨆ x, φ x) ≠ ⊤ → {x | t < (φ x / (⨆ x, φ x)).toReal}.Nonempty := by
        intro φ hs0 hst
        have : ENNReal.ofReal t * (⨆ x, φ x) < ⨆ x, φ x := by
          calc _ < 1 * (⨆ x, φ x) := ENNReal.mul_lt_mul_left hs0 hst hofr
            _ = _ := one_mul _
        obtain ⟨x, hx⟩ := lt_iSup_iff.1 this
        exact ⟨x, (hlt φ _ hs0 hst x (le_iSup φ x)).2 hx⟩
      apply pv_bm1 _ _ _ (measurableSet_lt measurable_const hFm) (measurableSet_lt measurable_const hGm)
        (hne f ha0 hfb) (hne g hb0 hgb) θ h0 h1
      intro x hx y hy
      have hx' := (hlt f a ha0 hfb x (hfa x)).1 hx
      have hy' := (hlt g b hb0 hgb y (hgb' y)).1 hy
      have h3 : ENNReal.ofReal t * m < h ((1-θ)*x+θ*y) := by
        refine lt_of_lt_of_le ?_ (H x y)
        have e : ENNReal.ofReal t * m = (ENNReal.ofReal t * a)^(1-θ) * (ENNReal.ofReal t * b)^θ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ENNReal.mul_rpow_of_nonneg _ _ h0.le, hm]
          have : ENNReal.ofReal t = ENNReal.ofReal t ^ (1-θ) * ENNReal.ofReal t ^ θ := by
            rw [← ENNReal.rpow_add _ _ (by simpa using ht0) ENNReal.ofReal_ne_top]; simp
          nth_rewrite 1 [this]; ring
        rw [e]
        exact ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow hx' hθ) (ENNReal.rpow_lt_rpow hy' h0)
      show t < (min 1 (h _ / m)).toReal
      rw [← ENNReal.ofReal_lt_iff_lt_toReal ht0.le (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))]
      exact lt_min hofr ((ENNReal.lt_div_iff_mul_lt (Or.inl hm0) (Or.inl hmt)).2 h3)
    · have z1 : {x | t < F x} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (hF1 x)).trans (by simpa using ht1)
      have z2 : {x | t < G x} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (hG1 x)).trans (by simpa using ht1)
      rw [z1, z2]; simp
  refine le_trans ?_ eK
  rw [eF, eG, ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ENNReal.mul_rpow_of_nonneg _ _ h0.le]
  calc _ = m * ((∫⁻ x, ENNReal.ofReal (F x))^(1-θ) * (∫⁻ x, ENNReal.ofReal (G x))^θ) := by rw [hm]; ring
    _ ≤ _ := by gcongr; exact (pv_amgm _ _ θ h0 h1).trans main

open MeasureTheory in
lemma pv_pl1 (f g h : ℝ → ENNReal) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1)
    (H : ∀ x y, f x ^ (1-θ) * g y ^ θ ≤ h ((1-θ)*x + θ*y)) :
    (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  have hθ : 0 < 1 - θ := by linarith
  have tr : ∀ φ : ℝ → ENNReal, Measurable φ → ∫⁻ x, φ x = ⨆ n : ℕ, ∫⁻ x, min (φ x) n := by
    intro φ hφ
    rw [← lintegral_iSup (fun n => hφ.min measurable_const) (fun m n hmn x => by dsimp only; gcongr)]
    congr 1; ext x
    apply le_antisymm
    · by_cases hx : φ x = ⊤
      · simp [hx, ENNReal.iSup_natCast]
      · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx
        exact le_iSup_of_le n (le_min le_rfl hn.le)
    · exact iSup_le fun n => min_le_left _ _
  rw [tr f hf, tr g hg]
  have e : ∀ (p : ℝ) (hp : 0 < p) (u : ℕ → ENNReal), (⨆ n, u n)^p = ⨆ n, (u n)^p := by
    intro p hp u
    exact (ENNReal.orderIsoRpow p hp).map_iSup u
  rw [e _ hθ, e _ h0]
  simp only [ENNReal.iSup_mul, ENNReal.mul_iSup]
  refine iSup_le fun n => iSup_le fun k => ?_
  have hb : ∀ (φ : ℝ → ENNReal) (n : ℕ), ⨆ x, min (φ x) (n:ENNReal) ≠ ⊤ := fun φ n =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun x => min_le_right _ _)
  apply pv_pl1_bdd _ _ h (hf.min measurable_const) (hg.min measurable_const) hh θ h0 h1 (hb _ _) (hb _ _)
  intro x y
  refine le_trans ?_ (H x y)
  gcongr <;> exact min_le_left _ _

open MeasureTheory in
lemma pv_pln (n : ℕ) : ∀ (f g h : (Fin n → ℝ) → ENNReal) (_ : Measurable f) (_ : Measurable g) (_ : Measurable h)
    (θ : ℝ) (_ : 0 < θ) (_ : θ < 1)
    (_ : ∀ x y, f x ^ (1-θ) * g y ^ θ ≤ h ((1-θ)•x + θ•y)),
    (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  induction n with
  | zero =>
    intro f g h hf hg hh θ h0 h1 H
    have e : ∀ φ : (Fin 0 → ℝ) → ENNReal, ∫⁻ x, φ x = φ 0 := by
      intro φ
      rw [volume_pi, Measure.pi_of_empty _ 0, lintegral_dirac]
    rw [e, e, e]
    refine (H 0 0).trans (le_of_eq ?_)
    congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    intro f g h hf hg hh θ h0 h1 H
    let c : ℝ × (Fin n → ℝ) → (Fin (n+1) → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
    have hcm : Measurable c := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurable
    have hc : ∀ s y, c (s, y) = Fin.cons s y := by
      intro s y
      simp only [c, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [Fin.insertNthEquiv_zero]; rfl
    have e : ∀ φ : (Fin (n+1) → ℝ) → ENNReal, Measurable φ → ∫⁻ x, φ x = ∫⁻ s, ∫⁻ y, φ (c (s, y)) := by
      intro φ hφ
      have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
      rw [← h2.lintegral_comp hφ]
      exact lintegral_prod _ (hφ.comp hcm).aemeasurable
    rw [e f hf, e g hg, e h hh]
    apply pv_pl1 _ _ _ (hf.comp hcm).lintegral_prod_right' (hg.comp hcm).lintegral_prod_right' (hh.comp hcm).lintegral_prod_right' θ h0 h1
    intro s t
    apply ih _ _ _ (by exact hf.comp (hcm.comp measurable_prodMk_left)) (by exact hg.comp (hcm.comp measurable_prodMk_left)) (by exact hh.comp (hcm.comp measurable_prodMk_left)) θ h0 h1
    intro x y
    refine (H _ _).trans (le_of_eq ?_)
    congr 1
    rw [hc, hc, hc]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

open MeasureTheory ProbabilityTheory in
open scoped Pointwise in
lemma pv_W_logconcave {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P)
    (l θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    (pvW (l • P))^θ ≤ pvW ((θ * l) • P) := by
  have hθ : 0 < 1 - θ := by linarith
  set κ : ℝ := (2*Real.pi)^(-(d:ℝ)/2) with hκ
  have hκ0 : 0 < κ := by positivity
  let u : Set (E d) → E d → ℝ := fun Q x => κ * Real.exp (-(Metric.infDist x Q)^2/2)
  have hu0 : ∀ Q x, 0 < u Q x := fun Q x => by positivity
  have hum : ∀ Q, Continuous (u Q) := by
    intro Q
    have := Metric.continuous_infDist_pt Q
    fun_prop
  have hui : ∀ Q : Set (E d), Q.Nonempty → IsCompact Q → Integrable (u Q) := by
    intro Q hQ hQc
    have := (pv_int_iff _).1 (pvF_expint Q hQ hQc)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [u, pvg, pvF]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hW : ∀ Q : Set (E d), Q.Nonempty → IsCompact Q → ENNReal.ofReal (pvW Q) = ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (u Q (WithLp.toLp 2 y)) := by
    intro Q hQ hQc
    unfold pvW
    rw [ofReal_integral_eq_lintegral_ofReal (hui Q hQ hQc) (ae_of_all _ fun x => (hu0 Q x).le)]
    exact ((PiLp.volume_preserving_toLp (Fin d)).lintegral_comp (hum Q).measurable.ennreal_ofReal).symm
  have h00 : pvW ({0} : Set (E d)) = 1 := by
    have := pv_int_eq (d := d) (fun _ => (1:ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    rw [this]
    unfold pvW pvg
    simp
  have hmeas : ∀ Q, Measurable (fun y : Fin d → ℝ => ENNReal.ofReal (u Q (WithLp.toLp 2 y))) := fun Q =>
    ((hum Q).measurable.comp (PiLp.volume_preserving_toLp (Fin d)).measurable).ennreal_ofReal
  have main := pv_pln d _ _ _ (hmeas {0}) (hmeas (l • P)) (hmeas ((θ*l) • P)) θ h0 h1 (by
    intro x y
    rw [ENNReal.ofReal_rpow_of_pos (hu0 _ _), ENNReal.ofReal_rpow_of_pos (hu0 _ _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    set X : E d := WithLp.toLp 2 x
    set Y : E d := WithLp.toLp 2 y
    have e : (WithLp.toLp 2 ((1-θ)•x + θ•y) : E d) = (1-θ)•X + θ•Y := rfl
    rw [e]
    simp only [u]
    rw [Real.mul_rpow hκ0.le (Real.exp_pos _).le, Real.mul_rpow hκ0.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
    have e2 : κ^(1-θ) * κ^θ = κ := by rw [← Real.rpow_add hκ0]; simp
    rw [mul_mul_mul_comm, e2, ← Real.exp_add]
    gcongr
    rw [Metric.infDist_singleton, dist_zero_right]
    obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := (hc.smul l).exists_infDist_eq_dist (hne.smul_set) Y
    have h3 : Metric.infDist ((1-θ)•X + θ•Y) ((θ*l)•P) ≤ (1-θ) * ‖X‖ + θ * Metric.infDist Y (l • P) := by
      refine (Metric.infDist_le_dist_of_mem (Set.smul_mem_smul_set ht)).trans ?_
      rw [h, dist_eq_norm, dist_eq_norm]
      have : (1-θ)•X + θ•Y - (θ*l)•t = (1-θ)•X + θ•(Y - l•t) := by rw [smul_sub, smul_smul]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.le, Real.norm_of_nonneg h0.le]
    set A := Metric.infDist Y (l • P)
    have h4 := pow_le_pow_left₀ Metric.infDist_nonneg h3 2
    have h5 : ((1-θ) * ‖X‖ + θ * A)^2 ≤ (1-θ) * ‖X‖^2 + θ * A^2 := by
      nlinarith [mul_nonneg (mul_nonneg hθ.le h0.le) (sq_nonneg (‖X‖ - A))]
    linarith)
  rw [← hW _ (Set.singleton_nonempty _) isCompact_singleton, ← hW _ hne.smul_set (hc.smul _), ← hW _ hne.smul_set (hc.smul _), h00] at main
  rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, ENNReal.ofReal_rpow_of_pos (pv_W_pos _ hne.smul_set (hc.smul _))] at main
  exact (ENNReal.ofReal_le_ofReal_iff (pv_W_pos _ hne.smul_set (hc.smul _)).le).1 main

open scoped Pointwise in
lemma pv_W_le_exp {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P)
    (l : ℝ) (hl : 0 < l) :
    pvW (l • P) ≤ Real.exp (l * pvM P) := by
  obtain ⟨C, hC⟩ := pv_W_upper P hne hc
  have hpos := pv_W_pos (l • P) hne.smul_set (hc.smul l)
  rw [← Real.log_le_iff_le_exp hpos]
  by_contra hcon
  push Not at hcon
  set η := Real.log (pvW (l • P)) - l * pvM P with hη
  have hη0 : 0 < η := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = |C| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ abs_nonneg C
  have hCD : C ≤ D := hD ▸ le_abs_self C
  set θ := min (1/2) (min (1/(l+1)) (η/(2*(D*l^2+1)))) with hθ
  have h0 : 0 < θ := by positivity
  have h1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h2 : θ * l ≤ 1 := by
    have : θ ≤ 1/(l+1) := (min_le_right _ _).trans (min_le_left _ _)
    calc θ * l ≤ 1/(l+1) * l := by gcongr
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  have h3 : θ * (D*l^2) < η := by
    have : θ ≤ η/(2*(D*l^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc θ * (D*l^2) ≤ η/(2*(D*l^2+1)) * (D*l^2+1) := by gcongr; linarith
      _ = η/2 := by field_simp
      _ < η := by linarith
  have h4 := (pv_W_logconcave P hne hc l θ h0 h1).trans (hC (θ*l) (by positivity) h2)
  have h5 : 1 + θ * l * pvM P + C * (θ*l)^2 ≤ Real.exp (θ * l * pvM P + C * (θ*l)^2) := by
    have := Real.add_one_le_exp (θ * l * pvM P + C * (θ*l)^2); linarith
  have h6 := h4.trans h5
  rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp] at h6
  have h7 : C * (θ*l)^2 ≤ θ * (θ * (D*l^2)) := by
    have : C * (θ*l)^2 ≤ D * (θ*l)^2 := by gcongr
    linarith
  have h8 : θ * Real.log (pvW (l • P)) ≤ θ * (l * pvM P + θ * (D*l^2)) := by linarith
  have h9 := le_of_mul_le_mul_left h8 h0
  linarith

open MeasureTheory in
open scoped Pointwise in
lemma pv_M_le {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hc : IsCompact P)
    (a : Fin (d+1) → ℝ) (ha : SteinerCoefficients P a) (i : Fin (d+1)) (hi : i.val = 1) :
    pvM P ≤ a i / Real.sqrt (2*Real.pi) := by
  set s := Real.sqrt (2*Real.pi)
  obtain ⟨C, hC⟩ := pv_W_upper P hne hc
  obtain ⟨C', hC'⟩ := pv_W_lower P hne hc
  let φ : ℝ → ℝ := fun l => ∑ j : Fin (d+1), a j * (l / s)^j.val
  have hφ : ∀ l, 0 < l → pvW (l • P) = φ l := fun l hl => pv_wills P hne hc a ha l hl
  have hcont : Continuous φ := by fun_prop
  have hder : HasDerivAt φ (a i / s) 0 := by
    have : HasDerivAt φ (∑ j : Fin (d+1), a j * ((j.val : ℝ) * (0 / s)^(j.val - 1) * (1/s))) 0 := by
      apply HasDerivAt.fun_sum
      intro j _
      exact (((hasDerivAt_id (0:ℝ)).div_const s).pow j.val).const_mul (a j)
    convert this using 1
    rw [Finset.sum_eq_single i]
    · rw [hi]; simp; ring
    · intro j _ hj
      have : j.val ≠ 1 := fun h => hj (Fin.ext (h.trans hi.symm))
      rcases Nat.lt_or_ge j.val 1 with h | h
      · have : j.val = 0 := by omega
        simp [this]
      · have : j.val - 1 ≠ 0 := by omega
        simp [this]
    · simp
  have hφ0 : φ 0 = 1 := by
    have t1 : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) := hcont.continuousAt.continuousWithinAt
    refine tendsto_nhds_unique t1 ?_
    have u1 : Filter.Tendsto (fun l : ℝ => 1 + l * pvM P - C' * l^2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have : Continuous (fun l : ℝ => 1 + l * pvM P - C' * l^2) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have u2 : Filter.Tendsto (fun l : ℝ => 1 + l * pvM P + C * l^2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have : Continuous (fun l : ℝ => 1 + l * pvM P + C * l^2) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u1 u2 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with l hl
      rw [← hφ l hl]; exact hC' l hl
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with l hl
      rw [← hφ l hl.1]; exact hC l hl.1 hl.2
  have t := hder.tendsto_slope_zero_right
  have u : Filter.Tendsto (fun l : ℝ => pvM P - C' * l) (nhdsWithin 0 (Set.Ioi 0)) (nhds (pvM P)) := by
    have : Continuous (fun l : ℝ => pvM P - C' * l) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine le_of_tendsto_of_tendsto u t ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl' : 0 < l := hl
  rw [zero_add, hφ0, ← hφ l hl, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hl']
  have := hC' l hl
  linarith

open MeasureTheory ProbabilityTheory in
open scoped Pointwise in
lemma pv_W_cover {d : ℕ} {ι : Type} (s : Finset ι) (P : Set (E d)) (hne : P.Nonempty)
    (hc : IsCompact P) (B : ι → Set (E d)) (hB : ∀ i ∈ s, IsCompact (B i))
    (hcov : P ⊆ ⋃ i ∈ s, B i) (l : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ i ∈ s, (B i).Nonempty → pvW (l • B i) ≤ D) : pvW (l • P) ≤ s.card * D := by
  classical
  let s' := s.filter (fun i => (B i).Nonempty)
  have hs' : ∀ i ∈ s', i ∈ s ∧ (B i).Nonempty := fun i hi => Finset.mem_filter.1 hi
  have h1 : pvW (l • P) ≤ ∑ i ∈ s', pvW (l • B i) := by
    simp_rw [pvW_eq]
    rw [← integral_finsetSum _ (fun i hi => pvF_expint _ (hs' i hi).2.smul_set ((hB i (hs' i hi).1).smul l))]
    apply integral_mono (pvF_expint _ hne.smul_set (hc.smul l)) (integrable_finsetSum _ (fun i hi => pvF_expint _ (hs' i hi).2.smul_set ((hB i (hs' i hi).1).smul l)))
    intro x
    obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := (hc.smul l).exists_infDist_eq_dist (hne.smul_set) x
    have := hcov ht
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, hti⟩ := this
    have hi' : i ∈ s' := Finset.mem_filter.2 ⟨hi, t, hti⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => Real.exp (pvF (l • B i) x)) (fun i _ => (Real.exp_pos _).le) hi')
    apply Real.exp_le_exp.2
    unfold pvF
    have h2 : Metric.infDist x (l • B i) ≤ Metric.infDist x (l • P) := by
      rw [h]; exact Metric.infDist_le_dist_of_mem (Set.smul_mem_smul_set hti)
    have := pow_le_pow_left₀ Metric.infDist_nonneg h2 2
    linarith
  refine h1.trans ?_
  calc _ ≤ ∑ i ∈ s', D := Finset.sum_le_sum fun i hi => hb i (hs' i hi).1 (hs' i hi).2
    _ = s'.card * D := by simp
    _ ≤ _ := by gcongr; exact Finset.filter_subset _ _

open scoped Pointwise in
lemma pv_W_singleton {d : ℕ} (P : Set (E d)) (hne : P.Nonempty) (hs : P.Subsingleton)
    (l : ℝ) (hl : 0 < l) : pvW (l • P) ≤ 1 := by
  obtain ⟨p, hp⟩ := hs.eq_empty_or_singleton.resolve_left hne.ne_empty
  subst hp
  have h := pv_W_le_exp {p} hne isCompact_singleton l hl
  have : pvM {p} = 0 := by
    unfold pvM pvh
    simp only [Set.image_singleton, csSup_singleton]
    exact (pv_int_inner p).2
  rw [this] at h; simpa using h

lemma pv_final (c N δ : ℝ) (hc : 0 < c) (hN : 0 < N) (hδ : 0 < δ)
    (h : ∀ j : ℕ, ∀ l : ℝ, 0 < l → c^j / (j.factorial : ℝ) * l^j ≤ N * Real.exp (l * (c - δ))) :
    False := by
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c - δ < c * r := by
    refine ⟨max (1/2) (1 - δ/(2*c)), by positivity, max_lt (by norm_num) (by linarith [show 0 < δ/(2*c) by positivity]), ?_⟩
    have h1 : c * (1 - δ/(2*c)) = c - δ/2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (1/2) (1 - δ/(2*c))) hc.le
    linarith
  have key : ∀ l : ℝ, 0 < l → Real.exp (c * l * r) ≤ N * Real.exp (l * (c - δ)) * (1 - r)⁻¹ := by
    intro l hl
    have h1 : HasSum (fun j : ℕ => (c*l*r)^j / (j.factorial : ℝ)) (Real.exp (c*l*r)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (c*l*r)
    have h2 := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (N * Real.exp (l * (c - δ)))
    refine hasSum_le (fun j => ?_) h1 h2
    have := mul_le_mul_of_nonneg_right (h j l hl) (pow_nonneg hr0.le j)
    refine le_trans (le_of_eq ?_) this
    rw [mul_pow, mul_pow]; ring
  set D := N * (1-r)⁻¹ with hD
  set η := c * r - (c - δ) with hη
  have hη0 : 0 < η := by linarith
  have hDp : 0 < D := mul_pos hN (inv_pos.2 (by linarith))
  have h3 := key (D/η) (by positivity)
  have h4 : c * (D/η) * r = D/η * (c-δ) + D := by
    have : D/η * η = D := by field_simp
    rw [hη] at this ⊢
    linear_combination this
  rw [h4, Real.exp_add] at h3
  have h5 := Real.exp_pos (D/η*(c-δ))
  have h6 := Real.add_one_lt_exp hDp.ne'
  have h7 : Real.exp (D/η*(c-δ)) * Real.exp D ≤ Real.exp (D/η*(c-δ)) * D := by
    refine h3.trans (le_of_eq ?_); rw [hD]; ring
  have := le_of_mul_le_mul_left h7 h5
  linarith

open scoped Pointwise in
lemma pv_key {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : Set H)
    (hcpt : IsCompact K) (hconv : Convex ℝ K) (c : ℝ) (hc : 0 < c)
    (hM : ∀ (d : ℕ) (Q : Set (E d)), FiniteSection K Q → pvM Q ≤ c) :
    ∃ N δ : ℝ, 0 < N ∧ 0 < δ ∧ ∀ (d : ℕ) (P : Set (E d)), FiniteSection K P → ∀ l : ℝ, 0 < l →
      pvW (l • P) ≤ N * Real.exp (l * (c - δ)) := by
  by_cases hs : K.Subsingleton
  · refine ⟨1, c, one_pos, hc, ?_⟩
    rintro d P ⟨hne, hPc, hPconv, a, f, hf⟩ l hl
    have : P.Subsingleton := by
      intro x hx y hy
      have := hs (hf ⟨x, hx, rfl⟩) (hf ⟨y, hy, rfl⟩)
      exact f.injective (add_left_cancel this)
    simpa using pv_W_singleton P hne this l hl
  · rw [Set.not_subsingleton_iff] at hs
    obtain ⟨u, hu, v, hv, huv⟩ := hs
    have hl0 : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
    set L := ‖u - v‖ with hL
    obtain ⟨R, hR⟩ := hcpt.isBounded.exists_norm_le
    obtain ⟨δ, hδ, hgain⟩ := pv_gain (L/4) (2*R) c (by positivity) hc
    obtain ⟨t, htK, htf, htc⟩ := hcpt.finite_cover_balls (e := L/32) (by positivity)
    have hsmall : ∀ (d : ℕ) (P : Set (E d)), P.Nonempty → IsCompact P → Convex ℝ P →
        ∀ (a : H) (f : E d →ₗᵢ[ℝ] H), (fun x => a + f x) '' P ⊆ K → ∀ x0 : H,
        (∀ p ∈ P, ‖(a + f p) - x0‖ ≤ L/32) → pvM P ≤ c - δ := by
      intro d P hne hPc hPconv a f hf x0 hx0
      obtain ⟨p, hp⟩ := hne
      have hfar : ∃ z ∈ K, L/4 ≤ ‖z - (a + f p)‖ := by
        by_contra hcon
        push Not at hcon
        have h1 := hcon u hu
        have h2 := hcon v hv
        have h3 : ‖u - v‖ ≤ ‖u - (a + f p)‖ + ‖v - (a + f p)‖ := by
          have : u - v = (u - (a + f p)) - (v - (a + f p)) := by abel
          rw [this]; exact norm_sub_le _ _
        linarith
      obtain ⟨z, hz, hzf⟩ := hfar
      obtain ⟨d', g, z', hg, hsec⟩ := pv_join K hconv P ⟨p, hp⟩ hPc hPconv a f hf z hz
      have hQc : IsCompact (g '' P) := hPc.image g.continuous
      have h1 := hgain d' (g '' P) (g p) z' hQc ⟨p, hp, rfl⟩ ?_ ?_ ?_ ?_
      · have h2 := pv_M_mono (insert z' (g '' P)) (convexHull ℝ (insert z' (g '' P)))
          (Set.insert_nonempty _ _) (hQc.insert _) hsec.2.1 (subset_convexHull _ _)
        have h3 := hM _ _ hsec
        rw [pv_M_isom _ _ hPc] at h1
        linarith
      · rintro _ ⟨q, hq, rfl⟩
        rw [← map_sub, g.norm_map, ← f.norm_map, map_sub]
        have e : f q - f p = ((a + f q) - x0) - ((a + f p) - x0) := by abel
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have := hx0 q hq
        have := hx0 p hp
        linarith
      · rw [hg]; exact hzf
      · rw [hg]
        refine (norm_sub_le _ _).trans ?_
        have := hR z hz
        have := hR _ (hf ⟨p, hp, rfl⟩)
        simp only at this
        linarith
      · rw [pv_M_isom _ _ hPc]; exact hM _ _ ⟨⟨p, hp⟩, hPc, hPconv, a, f, hf⟩
    refine ⟨htf.toFinset.card + 1, δ, by positivity, hδ, ?_⟩
    rintro d P ⟨hne, hPc, hPconv, a, f, hf⟩ l hl
    have hcont : Continuous (fun x : E d => a + f x) := by
      have := f.continuous
      fun_prop
    classical
    let e := htf.toFinset.equivFin.symm
    have hcl : ∀ x0 : H, IsClosed {p : E d | ‖(a + f p) - x0‖ ≤ L/32} := by
      intro x0
      exact isClosed_le (by fun_prop) continuous_const
    have := pv_W_cover (Finset.univ : Finset (Fin htf.toFinset.card)) P hne hPc
      (fun i => P ∩ {p | ‖(a + f p) - (e i : H)‖ ≤ L/32})
      (fun i _ => hPc.inter_right (hcl _)) ?_ l (Real.exp (l * (c - δ))) (Real.exp_pos _).le ?_
    · refine this.trans ?_
      have := Real.exp_pos (l * (c - δ))
      simp only [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · intro p hp
      have h1 := htc (hf ⟨p, hp, rfl⟩)
      simp only [Set.mem_iUnion] at h1 ⊢
      obtain ⟨x0, hx0, hb⟩ := h1
      refine ⟨e.symm ⟨x0, by simpa using hx0⟩, Finset.mem_univ _, hp, ?_⟩
      simp only [Equiv.apply_symm_apply, Set.mem_setOf_eq]
      rw [Metric.mem_ball, dist_eq_norm] at hb
      exact hb.le
    · intro i _ hi
      have hconv' : Convex ℝ (P ∩ {p | ‖(a + f p) - (e i : H)‖ ≤ L/32}) := by
        refine hPconv.inter ?_
        intro x hx y hy s t hs ht hst
        simp only [Set.mem_setOf_eq] at *
        have : a + f (s • x + t • y) - (e i : H)
            = s • (a + f x - (e i : H)) + t • (a + f y - (e i : H)) := by
          rw [map_add, map_smul, map_smul]
          have h1 : a - (e i : H) = s • (a - (e i : H)) + t • (a - (e i : H)) := by
            rw [← add_smul, hst, one_smul]
          have h2 : ∀ q : H, a + q - (e i : H) = (a - (e i : H)) + q := fun q => by abel
          rw [h2, h2, h2, smul_add, smul_add]
          nth_rewrite 1 [h1]
          abel
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
        calc _ ≤ s * (L/32) + t * (L/32) := by gcongr
          _ = L/32 := by rw [← add_mul, hst, one_mul]
      refine (pv_W_le_exp _ hi (hPc.inter_right (hcl _)) l hl).trans ?_
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hl.le
      exact hsmall d _ hi (hPc.inter_right (hcl _)) hconv' a f
        ((Set.image_mono Set.inter_subset_left).trans hf) (e i) (fun p hp => hp.2)

end Prove2MeIntrinsicVolumeCounterexamples.Proof_factorial_sequences_impossible

open Prove2MeIntrinsicVolumeCounterexamples.Proof_factorial_sequences_impossible

theorem Prove2MeIntrinsicVolumeCounterexamples.factorial_sequences_impossible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (K : Set H)
    (_hne : K.Nonempty) (_hcpt : IsCompact K) (_hconvex : Convex ℝ K)
    (_hfinite : intrinsicVolume K 1 ≠ ⊤)
    (c : ℝ) (_hc : 0 < c) :
    ¬ ∀ k : ℕ, intrinsicVolume K k = ENNReal.ofReal (factorialSequence c k) := by
  intro hV
  have hs : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hfs : ∀ k, 0 ≤ factorialSequence c k := fun k => by unfold factorialSequence; positivity
  have hub : ∀ (d : ℕ) (P : Set (E d)) (a : Fin (d+1) → ℝ) (i : Fin (d+1)),
      FiniteSection K P → SteinerCoefficients P a → a i ≤ factorialSequence c i.val := by
    intro d P a i hP ha
    have h1 : ENNReal.ofReal (a i) ≤ intrinsicVolume K i.val :=
      le_sSup ⟨d, i, P, a, rfl, hP, ha, rfl⟩
    rw [hV] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hfs _)).1 h1
  obtain ⟨N, δ, hN, hδ, hkey⟩ := pv_key K _hcpt _hconvex (c / Real.sqrt (2*Real.pi))
    (by positivity) (by
      intro d Q hQ
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have : pvM Q = 0 := by
          unfold pvM
          have : ∀ x : E 0, pvh Q x = 0 := by
            intro x
            unfold pvh
            have hx : x = 0 := Subsingleton.elim _ _
            subst hx
            simp [hQ.1.image_const]
          simp [this]
        rw [this]; positivity
      · obtain ⟨a, ha, -⟩ := pv_steiner_exists Q hQ.1 hQ.2.1 hQ.2.2.1
        have h1 := pv_M_le Q hQ.1 hQ.2.1 a ha ⟨1, by omega⟩ rfl
        have h2 := hub d Q a ⟨1, by omega⟩ hQ ha
        refine h1.trans ?_
        gcongr
        simpa [factorialSequence] using h2)
  apply pv_final (c / Real.sqrt (2*Real.pi)) N δ (by positivity) hN hδ
  intro j l hl
  have hmain : intrinsicVolume K j ≤ ENNReal.ofReal
      (N * Real.exp (l * (c / Real.sqrt (2*Real.pi) - δ)) / (l / Real.sqrt (2*Real.pi))^j) := by
    apply sSup_le
    rintro _ ⟨d, i, P, a, rfl, hP, ha, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (by positivity)]
    obtain ⟨b, hb, hb0⟩ := pv_steiner_exists P hP.1 hP.2.1 hP.2.2.1
    obtain rfl := pv_steiner_unique P a b ha hb
    refine le_trans ?_ (hkey d P hP l hl)
    rw [pv_wills P hP.1 hP.2.1 a ha l hl]
    exact Finset.single_le_sum (f := fun j : Fin (d+1) => a j * (l / Real.sqrt (2*Real.pi))^j.val)
      (fun j _ => mul_nonneg (hb0 j) (by positivity)) (Finset.mem_univ i)
  rw [hV, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ (by positivity)] at hmain
  refine le_trans (le_of_eq ?_) hmain
  unfold factorialSequence
  rw [div_pow, div_pow]
  ring
