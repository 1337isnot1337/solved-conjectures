-- Archive notice added by solved-conjectures. Prove2Me accepted the following adaptation on 28 December 2026.
-- https://prove2.me/submissions/d591bf0a-5ed6-45ec-9db7-0d8b43a472ad
-- @garyholm adapted Jaaaayden’s K-sequence proof to extract the C-sequence
-- conclusion and changed the final statement.
-- https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/k_positive_increasing.lean
-- The inherited header refers to the original contribution.
-- End of archive notice.
-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeBesselWeightLimits.Proof_k_positive_increasing.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeBesselWeightLimits

open Prove2MeBesselWeightLimits

open scoped BigOperators

namespace Prove2MeBesselWeightLimits.Proof_k_positive_increasing

noncomputable def pF (c : ℕ → ℝ) (y : ℝ) : ℝ := ∑' m, c m * y^m
def cb (c : ℕ → ℝ) : Prop := ∀ m, |c m| ≤ 1/(m.factorial:ℝ)
def cs (c : ℕ → ℝ) : ℕ → ℝ := fun m => (m+1) * c (m+1)

lemma cb_summ {c : ℕ → ℝ} (h : cb c) (y : ℝ) : Summable (fun m => c m * y^m) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial |y|)
  intro m
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |c m| * |y|^m ≤ 1/(m.factorial:ℝ) * |y|^m := by gcongr; exact h m
    _ = _ := by ring

lemma pF_deriv {c : ℕ → ℝ} (h : cb c) (y : ℝ) : HasDerivAt (pF c) (pF (cs c) y) y := by
  have hs : Summable (fun m:ℕ => 1/(m.factorial:ℝ) * (m * (|y|+1)^(m-1))) := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial (|y|+1)).congr ?_
    intro m
    have : (m.factorial:ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast
    field_simp
    try simp
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun m z => c m * z^m) (g' := fun m z => c m * (m * z^(m-1)))
    hs (t := Metric.ball 0 (|y|+1)) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun m z _ => (hasDerivAt_pow m z).const_mul (c m)) (by
      intro m z hz
      rw [mem_ball_zero_iff] at hz
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
      gcongr
      exact h m) (y₀ := 0) (by rw [mem_ball_zero_iff]; simp; positivity) (cb_summ h 0) (y := y) (by simp)
  have h2 : Summable (fun m:ℕ => c m * (m * y^(m-1))) := by
    apply Summable.of_norm_bounded hs
    intro m
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
    gcongr
    · exact h m
    · simp
  have e : ∑' m:ℕ, c m * (m * y^(m-1)) = pF (cs c) y := by
    rw [h2.tsum_eq_zero_add]
    simp only [pF, cs]
    simp
    apply tsum_congr; intro m; ring
  rw [← e]; exact key

noncomputable def cJ : ℕ → ℝ := fun m => (-1)^m / (4^m * (m.factorial:ℝ)^2)

lemma cJ_abs (m : ℕ) : |cJ m| = 1 / (4^m * (m.factorial:ℝ)^2) := by
  unfold cJ; rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
lemma cJ_succ (m : ℕ) : cJ (m+1) = - cJ m / (4*(m+1)^2) := by
  unfold cJ; rw [Nat.factorial_succ]; push_cast
  have : (m.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring
lemma cb_cJ : cb cJ := by
  intro m; rw [cJ_abs]
  have h1 : (1:ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
  have h2 : (1:ℝ) ≤ 4^m := one_le_pow₀ (by norm_num)
  gcongr
  nlinarith [mul_le_mul h2 (mul_le_mul h1 (le_refl (m.factorial:ℝ)) (by positivity) (by positivity)) (by positivity) (by positivity)]
lemma cb_step {c : ℕ → ℝ} (h : ∀ m, |c (m+1)| ≤ |c m| / (m+1)) (h0 : cb c) : cb (cs c) := by
  intro m
  unfold cs
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < m+1)]
  have := h m
  rw [le_div_iff₀ (by positivity)] at this
  linarith [h0 m]
lemma cb_cJ1 : cb (cs cJ) := by
  apply cb_step _ cb_cJ
  intro m
  rw [cJ_succ, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 4*((m:ℝ)+1)^2)]
  gcongr; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
lemma cb_cJ2 : cb (cs (cs cJ)) := by
  apply cb_step _ cb_cJ1
  intro m
  have : cs cJ (m+1) = - cs cJ m / (4 * (m+1)*(m+2)) := by
    unfold cs; rw [cJ_succ (m+1)]; push_cast; field_simp; ring
  rw [this, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 4*((m:ℝ)+1)*(m+2))]
  gcongr; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

noncomputable def f0 : ℝ → ℝ := pF cJ
noncomputable def f1 : ℝ → ℝ := pF (cs cJ)
noncomputable def f2 : ℝ → ℝ := pF (cs (cs cJ))
lemma f0_deriv (y : ℝ) : HasDerivAt f0 (f1 y) y := pF_deriv cb_cJ y
lemma f1_deriv (y : ℝ) : HasDerivAt f1 (f2 y) y := pF_deriv cb_cJ1 y
lemma f_ode (y : ℝ) : y * f2 y + f1 y + f0 y / 4 = 0 := by
  have h2 := cb_summ cb_cJ2 y
  have h1 := cb_summ cb_cJ1 y
  have h0 := cb_summ cb_cJ y
  have hs : Summable (fun m:ℕ => (m:ℝ) * cs cJ m * y^m) := by
      rw [← summable_nat_add_iff 1]
      refine (h2.mul_left y).congr ?_
      intro m; simp only [cs]; push_cast; ring
  have e : y * f2 y = ∑' m:ℕ, (m:ℝ) * cs cJ m * y^m := by
    rw [hs.tsum_eq_zero_add]
    unfold f2 pF
    rw [← tsum_mul_left]; simp
    apply tsum_congr; intro m; simp only [cs]; push_cast; ring
  rw [e]; unfold f1 f0 pF
  rw [← hs.tsum_add h1, ← tsum_div_const, ← (hs.add h1).tsum_add (h0.div_const 4)]
  rw [← tsum_zero (α := ℝ) (β := ℕ)]
  apply tsum_congr; intro m
  simp only [cs]; rw [cJ_succ]; field_simp; ring
lemma f0_zero : f0 0 = 1 := by
  unfold f0 pF
  rw [tsum_eq_single 0]
  · simp [cJ]
  · intro m hm; simp [hm]
lemma J0_eq (x : ℝ) : J0 x = f0 (x^2) := by
  unfold J0 f0 pF; apply tsum_congr; intro m
  have e : (4:ℝ)^m = 2^(2*m) := by rw [pow_mul]; norm_num
  unfold cJ; rw [div_pow, e, ← pow_mul]; field_simp
lemma J1_eq (x : ℝ) : J1 x = -2 * x * f1 (x^2) := by
  unfold J1 f1 pF; rw [← tsum_mul_left]; apply tsum_congr; intro m
  simp only [cs, cJ]; rw [Nat.factorial_succ, div_pow, ← pow_mul]; push_cast
  have : (m.factorial:ℝ) ≠ 0 := by positivity
  have e : (2:ℝ)^(2*m+1) = 2 * 4^m := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [e]
  field_simp; ring
lemma f0_neg_lb {x : ℝ} (hx : 0 ≤ x) : 1 + x/4 ≤ f0 (-x) := by
  have h0 := cb_summ cb_cJ (-x)
  have := h0.sum_le_tsum (Finset.range 2) (by
    intro m _
    unfold cJ
    have : (-1:ℝ)^m / (4^m * (m.factorial:ℝ)^2) * (-x)^m = x^m / (4^m * (m.factorial:ℝ)^2) := by
      rw [neg_pow x, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow]; norm_num
    rw [this]; positivity)
  unfold f0 pF
  refine le_trans (le_of_eq ?_) this
  simp [Finset.sum_range_succ, cJ]; ring


open MeasureTheory Set Filter Topology in
lemma Ip_deriv (k : ℝ → ℝ) (hk : IntegrableOn k (Ioi 0)) (p : ℝ) (hp : 0 < p) (y : ℝ) (hy : 0 < y) :
   HasDerivAt (fun y => ∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-p)) (-p * ∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(p+1))) y := by
  have hm : ∀ q z : ℝ, 0 < z → Continuous (fun v:ℝ => (z + v^2/4)^(-q)) := by
    intro q z hz
    apply Continuous.rpow_const (by fun_prop)
    intro v; left; positivity
  have hb : ∀ q z v: ℝ, 0 < q → 0 < z → (z + v^2/4)^(-q) ≤ z^(-q) := by
    intro q z v hq hz
    apply Real.rpow_le_rpow_of_nonpos hz (by nlinarith [sq_nonneg v]) (by linarith)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ))) (𝕜 := ℝ) (x₀ := y) (s := Ioi (y/2))
    (F := fun y v => k v * (y + v^2/4)^(-p)) (F' := fun y v => k v * (-p * (y + v^2/4)^(-(p+1))))
    (bound := fun v => ‖k v‖ * (p * (y/2)^(-(p+1)))) (Ioi_mem_nhds (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact hk.aestronglyMeasurable.mul (hm p z hz).aestronglyMeasurable)
    (by
      apply Integrable.mono' (hk.norm.mul_const (y^(-p))) (hk.aestronglyMeasurable.mul (hm p y hy).aestronglyMeasurable)
      refine Eventually.of_forall (fun v => ?_)
      rw [Pi.mul_apply, norm_mul]
      gcongr
      rw [Real.norm_of_nonneg (by positivity)]
      exact hb p y v hp hy)
    (hk.aestronglyMeasurable.mul ((hm (p+1) y hy).const_mul (-p) |>.aestronglyMeasurable))
    (by
      refine Eventually.of_forall (fun v z hz => ?_)
      have hz' : y/2 < z := hz
      have hz0 : 0 < z := by linarith
      rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by positivity : 0 ≤ (z + v^2/4)^(-(p+1)))]
      have := Real.rpow_le_rpow_of_nonpos (z := -(p+1)) (by linarith : 0 < y/2) (by nlinarith [sq_nonneg v] : y/2 ≤ z + v^2/4) (by linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hp.le) (norm_nonneg _))
    (hk.norm.mul_const _)
    (by
      refine Eventually.of_forall (fun v z hz => ?_)
      have hz' : y/2 < z := hz
      have hz0 : 0 < z := by linarith
      have h1 : HasDerivAt (fun z:ℝ => z + v^2/4) 1 z := (hasDerivAt_id z).add_const _
      have h2 := (h1.rpow_const (p := -p) (Or.inl (by positivity))).const_mul (k v)
      refine h2.congr_deriv ?_
      rw [one_mul, show -(p+1) = -p - 1 by ring])
  refine this.2.congr_deriv ?_
  rw [← integral_const_mul]
  congr 1; ext v; ring

open MeasureTheory Set Filter Topology in
lemma Ip_int (k : ℝ → ℝ) (hk : IntegrableOn k (Ioi 0)) (p : ℝ) (hp : 0 < p) (y : ℝ) (hy : 0 < y) :
   IntegrableOn (fun v => k v * (y + v^2/4)^(-p)) (Ioi 0) := by
  have hm : Continuous (fun v:ℝ => (y + v^2/4)^(-p)) := by
    apply Continuous.rpow_const (by fun_prop)
    intro v; left; positivity
  apply Integrable.mono' (hk.norm.mul_const (y^(-p))) (hk.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  refine Eventually.of_forall (fun v => ?_)
  rw [Pi.mul_apply, norm_mul]
  gcongr
  rw [Real.norm_of_nonneg (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos hy (by nlinarith [sq_nonneg v]) (by linarith)

open MeasureTheory Set Filter Topology in
lemma Ip_lim (k : ℝ → ℝ) (hk : IntegrableOn k (Ioi 0)) (p : ℝ) (hp : 0 < p) :
   Tendsto (fun y:ℝ => y^p * ∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-p)) atTop (𝓝 (∫ v in Ioi (0:ℝ), k v)) := by
  have : Tendsto (fun y:ℝ => ∫ v in Ioi (0:ℝ), k v * (y^p * (y + v^2/4)^(-p))) atTop (𝓝 (∫ v in Ioi (0:ℝ), k v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖k v‖)
    · filter_upwards [eventually_gt_atTop 0] with y hy
      have hm : Continuous (fun v:ℝ => (y + v^2/4)^(-p)) := by
        apply Continuous.rpow_const (by fun_prop)
        intro v; left; positivity
      exact hk.aestronglyMeasurable.mul (hm.const_mul _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with y hy
      refine Eventually.of_forall (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ y^p * (y + v^2/4)^(-p))]
      have : y^p * (y + v^2/4)^(-p) ≤ 1 := by
        calc y^p * (y + v^2/4)^(-p) ≤ y^p * y^(-p) := by
              gcongr y^p * ?_
              apply Real.rpow_le_rpow_of_nonpos hy (by nlinarith [sq_nonneg v]) (by linarith)
          _ = 1 := by rw [← Real.rpow_add hy]; simp
      nlinarith [norm_nonneg (k v)]
    · exact hk.norm
    · refine Eventually.of_forall (fun v => ?_)
      have h1 : Tendsto (fun y:ℝ => (1 + v^2/4 * y⁻¹)^(-p)) atTop (𝓝 ((1 + v^2/4 * 0)^(-p))) := by
        apply Tendsto.rpow_const
        · exact (tendsto_inv_atTop_zero.const_mul _).const_add _
        · left; simp
      have h2 := h1.const_mul (k v)
      simp only [mul_zero, add_zero, Real.one_rpow, mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      congr 1
      rw [show y + v^2/4 = y * (1 + v^2/4*y⁻¹) by field_simp, Real.mul_rpow hy.le (by positivity), ← mul_assoc, ← Real.rpow_add hy]
      simp
  refine this.congr (fun y => ?_)
  rw [← integral_const_mul]
  congr 1; ext v; ring


open MeasureTheory Set Filter Topology in
lemma isub {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) : IntegrableOn (fun v => f v - g v) (Ioi 0) := hf.sub hg
open MeasureTheory Set Filter Topology in
lemma iadd {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) : IntegrableOn (fun v => f v + g v) (Ioi 0) := hf.add hg
open MeasureTheory Set Filter Topology in
lemma pos_int (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0)) (hp : ∀ v, 0 < v → 0 < g v) : 0 < ∫ v in Ioi (0:ℝ), g v := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hg]
  · have : Function.support g ∩ Ioi 0 = Ioi 0 := by
      ext v; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]; intro hv; exact (hp v hv).ne'
    rw [this]; simp
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv using (hp v hv).le

lemma cosh_ge (t : ℝ) : Real.exp t / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
lemma cosh_ge' (t : ℝ) : t ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  rcases le_or_gt t 0 with h | h
  · linarith [Real.exp_pos (-t), Real.exp_pos t]
  · have := Real.quadratic_le_exp_of_nonneg h.le
    nlinarith [Real.exp_pos (-t), sq_nonneg (t-1)]

open MeasureTheory Set Filter Topology in
lemma cosh_int (n : ℕ) (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => Real.cosh t ^ n * Real.exp (-v * Real.cosh t)) (Ioi 0) := by
  have h1 : IntegrableOn (fun t => (n.factorial * (2/v)^n) * Real.exp (-(v/2) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < v/2)).const_mul _
  apply Integrable.mono' h1 (Continuous.aestronglyMeasurable (by fun_prop))
  refine Eventually.of_forall (fun t => ?_)
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := Real.pow_div_factorial_le_exp (v/2 * Real.cosh t) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  have h3 : Real.cosh t ^ n ≤ n.factorial * (2/v)^n * Real.exp (v/2 * Real.cosh t) := by
    have h4 : Real.cosh t ^ n = (2/v)^n * ((v/2)^n * Real.cosh t^n) := by
      rw [← mul_assoc, ← mul_pow]; rw [show 2/v*(v/2) = 1 by field_simp]; simp
    rw [h4]
    calc _ ≤ (2/v)^n * (Real.exp (v/2 * Real.cosh t) * n.factorial) := by gcongr
      _ = _ := by ring
  calc _ ≤ n.factorial * (2/v)^n * Real.exp (v/2 * Real.cosh t) * Real.exp (-v * Real.cosh t) := by gcongr
    _ = n.factorial * (2/v)^n * Real.exp (-(v/2) * Real.cosh t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.2; nlinarith [cosh_ge' t]

open MeasureTheory Set Filter Topology in
lemma cosh_der (n : ℕ) (v : ℝ) (hv : 0 < v) : HasDerivAt (fun v => ∫ t in Ioi (0:ℝ), Real.cosh t ^ n * Real.exp (-v * Real.cosh t))
    (- ∫ t in Ioi (0:ℝ), Real.cosh t ^ (n+1) * Real.exp (-v * Real.cosh t)) v := by
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ))) (𝕜 := ℝ) (x₀ := v) (s := Ioi (v/2))
    (F := fun v t => Real.cosh t ^ n * Real.exp (-v * Real.cosh t)) (F' := fun v t => -(Real.cosh t ^ (n+1) * Real.exp (-v * Real.cosh t)))
    (bound := fun t => Real.cosh t ^ (n+1) * Real.exp (-(v/2) * Real.cosh t)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall (fun z => Continuous.aestronglyMeasurable (by fun_prop)))
    (cosh_int n v hv)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (by
      refine Eventually.of_forall (fun t z hz => ?_)
      have hz' : v/2 < z := hz
      have hc : 0 < Real.cosh t := Real.cosh_pos t
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      gcongr)
    (cosh_int (n+1) (v/2) (by positivity))
    (by
      refine Eventually.of_forall (fun t z hz => ?_)
      have h1 : HasDerivAt (fun z:ℝ => -z * Real.cosh t) (-1 * Real.cosh t) z := ((hasDerivAt_id z).neg).mul_const _
      refine (h1.exp.const_mul (Real.cosh t ^ n)).congr_deriv ?_
      ring)
  refine this.2.congr_deriv ?_
  rw [integral_neg]

open MeasureTheory Set Filter Topology in
lemma coshlim (v : ℝ) (hv : 0 < v) : Tendsto (fun t => Real.exp (-v * Real.cosh t)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have : Tendsto Real.cosh atTop atTop := tendsto_atTop_mono cosh_ge' tendsto_id
  exact this.const_mul_atTop_of_neg (by linarith)

open MeasureTheory Set Filter Topology in
lemma kern : ∃ k k1 : ℝ → ℝ, (∀ v, 0 < v → 0 < k v) ∧ (∀ v, 0 < v → HasDerivAt k (k1 v) v) ∧
   (∀ v, 0 < v → HasDerivAt (fun v => v * k1 v) (v * k v) v) ∧
   (∀ v, 0 < v → k v ≤ 4 * (Real.sqrt v)⁻¹ * Real.exp (-v/2)) ∧ ∀ v, 0 < v → |v * k1 v| ≤ 1 + v * k v := by
  refine ⟨fun v => ∫ t in Ioi (0:ℝ), Real.cosh t ^ 0 * Real.exp (-v * Real.cosh t), fun v => -∫ t in Ioi (0:ℝ), Real.cosh t ^ 1 * Real.exp (-v * Real.cosh t), ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact pos_int _ (cosh_int 0 v hv) (fun t _ => by have := Real.cosh_pos t; positivity)
  · intro v hv; exact cosh_der 0 v hv
  · intro v hv
    refine ((hasDerivAt_id v).mul (cosh_der 1 v hv).neg).congr_deriv ?_
    have i0 := cosh_int 0 v hv
    have i1 := cosh_int 1 v hv
    have i2 := cosh_int 2 v hv
    have key : ∫ t in Ioi (0:ℝ), (v * (Real.cosh t^2 * Real.exp (-v * Real.cosh t)) - v * (Real.cosh t^0 * Real.exp (-v * Real.cosh t)) - Real.cosh t^1 * Real.exp (-v * Real.cosh t)) = 0 - (-Real.sinh 0 * Real.exp (-v * Real.cosh 0)) := by
      apply integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => -Real.sinh t * Real.exp (-v * Real.cosh t))
      · exact Continuous.continuousWithinAt (by fun_prop)
      · intro t _
        have h1 : HasDerivAt (fun t:ℝ => -v * Real.cosh t) (-v * Real.sinh t) t := (Real.hasDerivAt_cosh t).const_mul _
        refine ((Real.hasDerivAt_sinh t).neg.mul h1.exp).congr_deriv ?_
        have := Real.cosh_sq t
        simp only [Pi.neg_apply]
        linear_combination (-v * Real.exp (-v * Real.cosh t)) * this
      · exact ((i2.const_mul v).sub (i0.const_mul v)).sub i1
      · have h2 : Tendsto (fun t => Real.cosh t * Real.exp (-v * Real.cosh t)) atTop (𝓝 0) := by
          have h3 : Tendsto Real.cosh atTop atTop := tendsto_atTop_mono cosh_ge' tendsto_id
          have h4 : Tendsto (fun x:ℝ => x * Real.exp (-v * x)) atTop (𝓝 0) := by
            have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hv)
            have := this.const_mul v⁻¹
            simp only [mul_zero] at this
            refine this.congr (fun x => ?_)
            simp only [Function.comp, id, pow_one, neg_mul]; field_simp
          exact h4.comp h3
        apply squeeze_zero_norm _ h2
        intro t
        rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        rw [abs_le]
        constructor <;> rw [Real.sinh_eq, Real.cosh_eq] <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]
    rw [integral_sub (isub (i2.const_mul v) (i0.const_mul v)) i1, integral_sub (i2.const_mul v) (i0.const_mul v), integral_const_mul, integral_const_mul] at key
    simp only [Real.sinh_zero, neg_zero, zero_mul, sub_zero] at key
    simp only [id, Pi.neg_apply]
    norm_num at key ⊢
    linarith
  · intro v hv
    have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
    have h1 : ∫ t in Ioi (0:ℝ), Real.exp (-(1/2) * t) = 2 := by
      have := integral_exp_mul_Ioi (a := -(1/2:ℝ)) (by norm_num) 0
      rw [this]; norm_num
    have i1 : IntegrableOn (fun t:ℝ => Real.exp (-(1/2) * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ) < 1/2)
    calc _ ≤ ∫ t in Ioi (0:ℝ), (2 * (Real.sqrt v)⁻¹ * Real.exp (-v/2)) * Real.exp (-(1/2) * t) := by
          apply integral_mono (cosh_int 0 v hv) (i1.const_mul _)
          intro t
          simp only [pow_zero, one_mul]
          have hc := cosh_ge t
          have hc1 := Real.one_le_cosh t
          set E := Real.exp (1/2 * t) with hE
          have hE2 : Real.exp t = E^2 := by rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hEp : 0 < E := Real.exp_pos _
          have hE3 : Real.exp (-(1/2) * t) = E⁻¹ := by rw [hE, ← Real.exp_neg]; congr 1; ring
          have h5 : Real.exp (-v * Real.cosh t) ≤ Real.exp (-v/2) * Real.exp (-(Real.sqrt v * E/2)^2) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2
            rw [div_pow, mul_pow, Real.sq_sqrt hv.le]
            rw [hE2] at hc; nlinarith
          have h6 : Real.exp (-(Real.sqrt v * E/2)^2) ≤ (Real.sqrt v * E/2)⁻¹ := by
            have hX : 0 < Real.sqrt v * E/2 := by positivity
            rw [Real.exp_neg]; apply inv_anti₀ hX
            nlinarith [Real.add_one_le_exp ((Real.sqrt v * E/2)^2), sq_nonneg (Real.sqrt v * E/2 - 1)]
          rw [hE3]
          calc _ ≤ Real.exp (-v/2) * (Real.sqrt v * E/2)⁻¹ := h5.trans (by gcongr)
            _ = _ := by field_simp
      _ = _ := by rw [integral_const_mul, h1]; ring
  · intro v hv
    have i0 := cosh_int 0 v hv
    have i1 := cosh_int 1 v hv
    have js : IntegrableOn (fun t => v * Real.sinh t * Real.exp (-v * Real.cosh t)) (Ioi 0) := by
      apply Integrable.mono' (i1.const_mul v) (Continuous.aestronglyMeasurable (by fun_prop))
      refine Eventually.of_forall (fun t => ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hv.le, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one, ← mul_assoc]
      gcongr
      rw [abs_le]
      constructor <;> rw [Real.sinh_eq, Real.cosh_eq] <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]
    have key : ∫ t in Ioi (0:ℝ), v * Real.sinh t * Real.exp (-v * Real.cosh t) = 0 - (-Real.exp (-v * Real.cosh 0)) := by
      apply integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => -Real.exp (-v * Real.cosh t))
      · exact Continuous.continuousWithinAt (by fun_prop)
      · intro t _
        have h1 : HasDerivAt (fun t:ℝ => -v * Real.cosh t) (-v * Real.sinh t) t := (Real.hasDerivAt_cosh t).const_mul _
        refine (h1.exp.neg).congr_deriv ?_
        ring
      · exact js
      · simpa using (coshlim v hv).neg
    have h2 : v * ∫ t in Ioi (0:ℝ), Real.cosh t ^ 1 * Real.exp (-v * Real.cosh t) ≤ 1 + v * ∫ t in Ioi (0:ℝ), Real.cosh t ^ 0 * Real.exp (-v * Real.cosh t) := by
      have h3 : Real.exp (-v * Real.cosh 0) ≤ 1 := by rw [Real.exp_le_one_iff]; simp; exact hv.le
      calc _ = ∫ t in Ioi (0:ℝ), v * (Real.cosh t ^ 1 * Real.exp (-v * Real.cosh t)) := by rw [integral_const_mul]
        _ ≤ ∫ t in Ioi (0:ℝ), (v * Real.sinh t * Real.exp (-v * Real.cosh t) + v * (Real.cosh t^0 * Real.exp (-v * Real.cosh t))) := by
            apply setIntegral_mono_on (i1.const_mul v) (js.add (i0.const_mul v)) measurableSet_Ioi
            intro t ht
            have h4 : Real.cosh t ≤ Real.sinh t + 1 := by
              rw [Real.sinh_eq, Real.cosh_eq]
              have : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; have : 0 < t := ht; linarith
              linarith
            have h5 : 0 ≤ v * Real.exp (-v * Real.cosh t) := by positivity
            show v * (Real.cosh t ^ 1 * Real.exp (-v * Real.cosh t)) ≤ v * Real.sinh t * Real.exp (-v * Real.cosh t) + v * (Real.cosh t^0 * Real.exp (-v * Real.cosh t))
            simp only [pow_one, pow_zero]
            nlinarith
        _ = _ := by rw [integral_add js (i0.const_mul v), key, integral_const_mul]
        _ ≤ _ := by linarith
    have h6 : 0 ≤ ∫ t in Ioi (0:ℝ), Real.cosh t ^ 1 * Real.exp (-v * Real.cosh t) := by
      apply setIntegral_nonneg measurableSet_Ioi; intro t _; have := Real.cosh_pos t; positivity
    rw [mul_neg, abs_neg, abs_of_nonneg (by positivity)]
    exact h2


lemma const_Ioi (W : ℝ → ℝ) (h : ∀ y, 0 < y → HasDerivAt W 0 y) : ∀ y z, 0 < y → 0 < z → W y = W z := by
  have key : ∀ y z, 0 < y → y < z → W y = W z := by
    intro y z hy hyz
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hyz
      (fun x hx => (h x (lt_of_lt_of_le hy hx.1)).continuousAt.continuousWithinAt) (fun x hx => h x (hy.trans hx.1))
    have : z - y ≠ 0 := by linarith
    field_simp at hc; linarith
  intro y z hy hz
  rcases lt_trichotomy y z with h1 | h1 | h1
  · exact key y z hy h1
  · rw [h1]
  · exact (key z y hz h1).symm

lemma rp_step (s p : ℝ) (hs : 0 < s) : s * s^(-(p+1)) = s^(-p) := by
  nth_rw 1 [← Real.rpow_one s]
  rw [← Real.rpow_add hs]; congr 1; ring

open MeasureTheory Set Filter Topology in
lemma k_intble (k k1 : ℝ → ℝ) (h0 : ∀ v, 0 < v → 0 < k v) (h1 : ∀ v, 0 < v → HasDerivAt k (k1 v) v)
   (h3 : ∀ v, 0 < v → k v ≤ 4 * (Real.sqrt v)⁻¹ * Real.exp (-v/2)) : IntegrableOn k (Ioi 0) := by
  have hc : ContinuousOn k (Ioi 0) := fun v hv => (h1 v hv).continuousAt.continuousWithinAt
  have hg : IntegrableOn (fun v:ℝ => 4 * (v^(-(1/2):ℝ) * Real.exp (-(1/2) * v^(1:ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)).const_mul 4
  apply Integrable.mono' hg (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
  have hv' : 0 < v := hv
  rw [Real.norm_of_nonneg (h0 v hv).le]
  refine (h3 v hv).trans (le_of_eq ?_)
  rw [Real.rpow_one, Real.rpow_neg hv'.le, Real.sqrt_eq_rpow, mul_assoc]
  congr 3; ring

open MeasureTheory Set Filter Topology in
lemma ode_I (k k1 : ℝ → ℝ) (h0 : ∀ v, 0 < v → 0 < k v) (h1 : ∀ v, 0 < v → HasDerivAt k (k1 v) v)
   (h2 : ∀ v, 0 < v → HasDerivAt (fun v => v * k1 v) (v * k v) v)
   (h3 : ∀ v, 0 < v → k v ≤ 4 * (Real.sqrt v)⁻¹ * Real.exp (-v/2)) (h4 : ∀ v, 0 < v → |v * k1 v| ≤ 1 + v * k v)
   (y : ℝ) (hy : 0 < y) :
   1/2 * (∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(1/2:ℝ))) - (y+1)/2 * (∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(3/2:ℝ)))
     + 9/4*y * (∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(5/2:ℝ))) - 15/8*y^2 * (∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(7/2:ℝ))) = 0 := by
  have hk := k_intble k k1 h0 h1 h3
  have i1 := (Ip_int k hk (1/2) (by norm_num) y hy).const_mul (1/2)
  have i3 := (Ip_int k hk (3/2) (by norm_num) y hy).const_mul ((y+1)/2)
  have i5 := (Ip_int k hk (5/2) (by norm_num) y hy).const_mul (9/4*y)
  have i7 := (Ip_int k hk (7/2) (by norm_num) y hy).const_mul (15/8*y^2)
  set Z : ℝ → ℝ := fun v => (v * k1 v) * (v * (y + v^2/4)^(-(3/2:ℝ)))/8 - k v * (v * (y + v^2/4)^(-(3/2:ℝ)) - 3/4 * v^3 * (y + v^2/4)^(-(5/2:ℝ)))/8 with hZ
  have hs : ∀ v:ℝ, 0 < y + v^2/4 := fun v => by positivity
  have r5 : ∀ v:ℝ, (y + v^2/4) * (y + v^2/4)^(-(5/2:ℝ)) = (y + v^2/4)^(-(3/2:ℝ)) := by
    intro v; have := rp_step _ (3/2) (hs v); norm_num at this ⊢; exact this
  have r3 : ∀ v:ℝ, (y + v^2/4) * (y + v^2/4)^(-(3/2:ℝ)) = (y + v^2/4)^(-(1/2:ℝ)) := by
    intro v; have := rp_step _ (1/2) (hs v); norm_num at this ⊢; exact this
  have r7 : ∀ v:ℝ, (y + v^2/4) * (y + v^2/4)^(-(7/2:ℝ)) = (y + v^2/4)^(-(5/2:ℝ)) := by
    intro v; have := rp_step _ (5/2) (hs v); norm_num at this ⊢; exact this
  have bZ : ∀ v, 0 < v → |Z v| ≤ v * (y + v^2/4)^(-(3/2:ℝ)) * (1 + v * k v + 3 * k v) := by
    intro v hv
    have a0 := h0 v hv
    have a4 := h4 v hv
    have p3 : 0 < (y + v^2/4)^(-(3/2:ℝ)) := Real.rpow_pos_of_pos (hs v) _
    have p5 : 0 < (y + v^2/4)^(-(5/2:ℝ)) := Real.rpow_pos_of_pos (hs v) _
    have e5 := r5 v
    set A := (y + v^2/4)^(-(3/2:ℝ))
    set D := (y + v^2/4)^(-(5/2:ℝ))
    have b5 : v^2/4 * D ≤ A := by nlinarith [mul_pos hy p5]
    have b6 : 0 ≤ v^2/4 * D := by positivity
    have e : Z v = v * A * ((v * k1 v) - k v)/8 + 3 * v * k v * (v^2/4 * D)/8 := by simp only [hZ]; ring
    have c1 : |v * A * ((v * k1 v) - k v)/8| ≤ v * A * (1 + v * k v + k v) / 8 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < v * A), abs_of_pos (by norm_num : (0:ℝ) < 8)]
      gcongr
      calc _ ≤ |v * k1 v| + |k v| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_pos a0]; linarith
    have c2 : |3 * v * k v * (v^2/4 * D)/8| ≤ 3 * v * k v * A / 8 := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add c1 c2).trans ?_)
    have : 0 ≤ v * A := by positivity
    have : 0 ≤ v * A * (v * k v) := by positivity
    have : 0 ≤ v * A * k v := by positivity
    nlinarith
  have kb : ∀ v, 0 < v → k v ≤ 4 * (Real.sqrt v)⁻¹ := by
    intro v hv
    refine (h3 v hv).trans ?_
    have : Real.exp (-v/2) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h5 : 0 ≤ 4 * (Real.sqrt v)⁻¹ := by positivity
    nlinarith
  have key : ∫ v in Ioi (0:ℝ), (1/2 * (k v * (y + v^2/4)^(-(1/2:ℝ))) - (y+1)/2 * (k v * (y + v^2/4)^(-(3/2:ℝ)))
     + 9/4*y * (k v * (y + v^2/4)^(-(5/2:ℝ))) - 15/8*y^2 * (k v * (y + v^2/4)^(-(7/2:ℝ)))) = 0 - Z 0 := by
    apply integral_Ioi_of_hasDerivAt_of_tendsto (f := Z)
    · have Z0 : Z 0 = 0 := by simp [hZ]
      rw [ContinuousWithinAt, Z0]
      have t : Tendsto (fun v:ℝ => y^(-(3/2:ℝ)) * (v + 4 * v * Real.sqrt v + 12 * Real.sqrt v)) (𝓝[≥] 0) (𝓝 0) := by
        have : Continuous (fun v:ℝ => y^(-(3/2:ℝ)) * (v + 4 * v * Real.sqrt v + 12 * Real.sqrt v)) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici 0))
        simpa using this
      apply squeeze_zero_norm' _ t
      filter_upwards [self_mem_nhdsWithin] with v hv
      rcases (show (0:ℝ) ≤ v from hv).eq_or_lt with h | h
      · rw [← h, Z0]; simp
      · refine (bZ v h).trans ?_
        have hsq : 0 < Real.sqrt v := Real.sqrt_pos.2 h
        have e1 : (y + v^2/4)^(-(3/2:ℝ)) ≤ y^(-(3/2:ℝ)) := Real.rpow_le_rpow_of_nonpos hy (by nlinarith [sq_nonneg v]) (by norm_num)
        have e2 := kb v h
        have a0 := h0 v h
        have e3 : v * (Real.sqrt v)⁻¹ = Real.sqrt v := by
          nth_rw 1 [← Real.mul_self_sqrt h.le]; field_simp
        have e4 : v * k v ≤ 4 * Real.sqrt v := by
          calc v * k v ≤ v * (4 * (Real.sqrt v)⁻¹) := by gcongr
            _ = 4 * (v * (Real.sqrt v)⁻¹) := by ring
            _ = _ := by rw [e3]
        have p : 0 < y^(-(3/2:ℝ)) := Real.rpow_pos_of_pos hy _
        calc _ = (y + v^2/4)^(-(3/2:ℝ)) * (v + v * (v * k v) + 3 * (v * k v)) := by ring
          _ ≤ y^(-(3/2:ℝ)) * (v + v * (4 * Real.sqrt v) + 3 * (4 * Real.sqrt v)) := by gcongr
          _ = _ := by ring
    · intro v hv
      have hv' : 0 < v := hv
      have d1 : HasDerivAt (fun v:ℝ => y + v^2/4) (v/2) v := by
        refine (((hasDerivAt_pow 2 v).div_const 4).const_add y).congr_deriv ?_
        push_cast; ring
      have d3 : HasDerivAt (fun v:ℝ => (y + v^2/4)^(-(3/2:ℝ))) (-(3/4) * v * (y + v^2/4)^(-(5/2:ℝ))) v := by
        refine (d1.rpow_const (p := -(3/2)) (Or.inl (hs v).ne')).congr_deriv ?_
        rw [show (-(3/2:ℝ) - 1) = -(5/2) by norm_num]; ring
      have d5 : HasDerivAt (fun v:ℝ => (y + v^2/4)^(-(5/2:ℝ))) (-(5/4) * v * (y + v^2/4)^(-(7/2:ℝ))) v := by
        refine (d1.rpow_const (p := -(5/2)) (Or.inl (hs v).ne')).congr_deriv ?_
        rw [show (-(5/2:ℝ) - 1) = -(7/2) by norm_num]; ring
      have D := (((h2 v hv').mul ((hasDerivAt_id v).mul d3)).div_const 8).sub
        (((h1 v hv').mul (((hasDerivAt_id v).mul d3).sub (((hasDerivAt_pow 3 v).const_mul (3/4)).mul d5))).div_const 8)
      refine D.congr_deriv ?_
      have e3 := r3 v; have e5 := r5 v; have e7 := r7 v
      simp only [id, Pi.mul_apply, Pi.sub_apply]
      rw [← e3, ← e5, ← e7]
      push_cast; ring
    · exact ((i1.sub i3).add i5).sub i7
    · have t : Tendsto (fun v:ℝ => 136 * v⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (136:ℝ)
      apply squeeze_zero_norm' _ t
      filter_upwards [eventually_ge_atTop 1] with v hv
      have h : 0 < v := by linarith
      refine (bZ v h).trans ?_
      have a0 := h0 v h
      have k4 : k v ≤ 4 := by
        refine (kb v h).trans ?_
        have : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hv)
        linarith
      have e1 : (y + v^2/4)^(-(3/2:ℝ)) ≤ 8 * (v^3)⁻¹ := by
        calc _ ≤ ((v/2)^2)^(-(3/2:ℝ)) := Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
          _ = 8 * (v^3)⁻¹ := by
            rw [← Real.rpow_natCast (v/2) 2, ← Real.rpow_mul (by positivity)]
            norm_num
            field_simp; norm_num
      calc _ ≤ v * (8 * (v^3)⁻¹) * (v + v * 4 + 3 * (4 * v)) := by gcongr; nlinarith
        _ = _ := by field_simp; norm_num
  have Z0 : Z 0 = 0 := by simp [hZ]
  rw [integral_sub (iadd (isub i1 i3) i5) i7, integral_add (isub i1 i3) i5, integral_sub i1 i3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, Z0, sub_zero] at key
  exact key

open MeasureTheory Set Filter Topology in
lemma Hex : ∃ (H H1 H2 : ℝ → ℝ) (n : ℝ), 0 < n ∧ (∀ y, 0 < y → 0 < H y ∧ 0 < H1 y ∧ HasDerivAt H (H1 y) y ∧ HasDerivAt H1 (H2 y) y ∧
    0 < (H1 y)^2 + H y * H2 y ∧ 2 * H y * H2 y - (H1 y)^2 + (1/y + 1/y^2) * (H y)^2 = n^2) ∧
    Tendsto (fun y => H y / Real.sqrt y) atTop (𝓝 n) ∧ Tendsto (fun y => Real.sqrt y * H1 y) atTop (𝓝 (n/2)) := by
  obtain ⟨k, k1, h0, h1, h2, h3, h4⟩ := kern
  have hk := k_intble k k1 h0 h1 h3
  have hode := ode_I k k1 h0 h1 h2 h3 h4
  set n := ∫ v in Ioi (0:ℝ), k v with hn
  have npos : 0 < n := pos_int k hk h0
  set I1 : ℝ → ℝ := fun y => ∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(1/2:ℝ)) with hI1
  set I3 : ℝ → ℝ := fun y => ∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(3/2:ℝ)) with hI3
  set I5 : ℝ → ℝ := fun y => ∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(5/2:ℝ)) with hI5
  set I7 : ℝ → ℝ := fun y => ∫ v in Ioi (0:ℝ), k v * (y + v^2/4)^(-(7/2:ℝ)) with hI7
  have D1 : ∀ y, 0 < y → HasDerivAt I1 (-(1/2) * I3 y) y := by
    intro y hy; have := Ip_deriv k hk (1/2) (by norm_num) y hy
    rw [show (1/2:ℝ)+1 = 3/2 by norm_num] at this; exact this
  have D3 : ∀ y, 0 < y → HasDerivAt I3 (-(3/2) * I5 y) y := by
    intro y hy; have := Ip_deriv k hk (3/2) (by norm_num) y hy
    rw [show (3/2:ℝ)+1 = 5/2 by norm_num] at this; exact this
  have D5 : ∀ y, 0 < y → HasDerivAt I5 (-(5/2) * I7 y) y := by
    intro y hy; have := Ip_deriv k hk (5/2) (by norm_num) y hy
    rw [show (5/2:ℝ)+1 = 7/2 by norm_num] at this; exact this
  have i1 := fun y hy => Ip_int k hk (1/2) (by norm_num) y hy
  have i3 := fun y hy => Ip_int k hk (3/2) (by norm_num) y hy
  have i5 := fun y hy => Ip_int k hk (5/2) (by norm_num) y hy
  have p1 : ∀ y, 0 < y → 0 < I1 y := fun y hy => pos_int _ (i1 y hy) (fun v hv => by have := h0 v hv; positivity)
  have p3 : ∀ y, 0 < y → 0 < I3 y := fun y hy => pos_int _ (i3 y hy) (fun v hv => by have := h0 v hv; positivity)
  have p5 : ∀ y, 0 < y → 0 < I5 y := fun y hy => pos_int _ (i5 y hy) (fun v hv => by have := h0 v hv; positivity)
  have r3 : ∀ y v:ℝ, 0 < y → (y + v^2/4) * (y + v^2/4)^(-(3/2:ℝ)) = (y + v^2/4)^(-(1/2:ℝ)) := by
    intro y v hy; have := rp_step (y+v^2/4) (1/2) (by positivity); norm_num at this ⊢; exact this
  have r5 : ∀ y v:ℝ, 0 < y → (y + v^2/4) * (y + v^2/4)^(-(5/2:ℝ)) = (y + v^2/4)^(-(3/2:ℝ)) := by
    intro y v hy; have := rp_step (y+v^2/4) (3/2) (by positivity); norm_num at this ⊢; exact this
  have q13 : ∀ y, 0 < y → 0 < I1 y - y * I3 y := by
    intro y hy
    have := pos_int (fun v => k v * (y + v^2/4)^(-(1/2:ℝ)) - y * (k v * (y + v^2/4)^(-(3/2:ℝ)))) ((i1 y hy).sub ((i3 y hy).const_mul y))
      (fun v hv => by
        have a := h0 v hv
        have hv' : 0 < v := hv
        rw [← r3 y v hy]
        have : k v * ((y + v^2/4) * (y + v^2/4)^(-(3/2:ℝ))) - y * (k v * (y + v^2/4)^(-(3/2:ℝ))) = k v * (v^2/4) * (y + v^2/4)^(-(3/2:ℝ)) := by ring
        rw [this]; positivity)
    rw [integral_sub (i1 y hy) ((i3 y hy).const_mul y), integral_const_mul] at this
    exact this
  have cs : ∀ y, 0 < y → I3 y ^ 2 ≤ I1 y * I5 y := by
    intro y hy
    have h : ∀ c, 0 ≤ I1 y - 2 * c * I3 y + c^2 * I5 y := by
      intro c
      have : 0 ≤ ∫ v in Ioi (0:ℝ), (k v * (y + v^2/4)^(-(1/2:ℝ)) - 2 * c * (k v * (y + v^2/4)^(-(3/2:ℝ))) + c^2 * (k v * (y + v^2/4)^(-(5/2:ℝ)))) := by
        apply setIntegral_nonneg measurableSet_Ioi
        intro v hv
        have a := h0 v hv
        rw [← r3 y v hy, ← r5 y v hy]
        have : k v * ((y + v^2/4) * ((y + v^2/4) * (y + v^2/4)^(-(5/2:ℝ)))) - 2 * c * (k v * ((y + v^2/4) * (y + v^2/4)^(-(5/2:ℝ)))) + c^2 * (k v * (y + v^2/4)^(-(5/2:ℝ))) = k v * (y + v^2/4)^(-(5/2:ℝ)) * ((y + v^2/4) - c)^2 := by ring
        rw [this]; positivity
      rw [integral_add (isub (i1 y hy) ((i3 y hy).const_mul _)) ((i5 y hy).const_mul _), integral_sub (i1 y hy) ((i3 y hy).const_mul _), integral_const_mul, integral_const_mul] at this
      exact this
    have h5 := h (I3 y / I5 y)
    have h6 := p5 y hy
    have h7 : I1 y - 2 * (I3 y / I5 y) * I3 y + (I3 y / I5 y)^2 * I5 y = (I1 y * I5 y - I3 y^2) / I5 y := by field_simp; ring
    rw [h7] at h5
    have := (div_nonneg_iff.1 h5)
    rcases this with h | h
    · linarith [h.1]
    · linarith [h.2]
  have L1 := Ip_lim k hk (1/2) (by norm_num)
  have L3 := Ip_lim k hk (3/2) (by norm_num)
  have L5 := Ip_lim k hk (5/2) (by norm_num)
  have s2 : ∀ y:ℝ, 0 < y → y^(1/2:ℝ) * y^(1/2:ℝ) = y := by
    intro y hy; rw [← Real.rpow_add hy]; norm_num
  have s3 : ∀ y:ℝ, 0 < y → y^(3/2:ℝ) = y * y^(1/2:ℝ) := by
    intro y hy; nth_rw 2 [← Real.rpow_one y]; rw [← Real.rpow_add hy]; norm_num
  have s5 : ∀ y:ℝ, 0 < y → y^(5/2:ℝ) = y^2 * y^(1/2:ℝ) := by
    intro y hy; rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]; norm_num
  set H : ℝ → ℝ := fun y => y * I1 y with hH
  set H1 : ℝ → ℝ := fun y => I1 y - y/2 * I3 y with hH1
  set H2 : ℝ → ℝ := fun y => -I3 y + 3/4 * y * I5 y with hH2
  set H3 : ℝ → ℝ := fun y => 9/4 * I5 y - 15/8 * y * I7 y with hH3
  have E1 : ∀ y, 0 < y → HasDerivAt H (H1 y) y := by
    intro y hy
    refine ((hasDerivAt_id y).mul (D1 y hy)).congr_deriv ?_
    simp only [hH1, id]; ring
  have E2 : ∀ y, 0 < y → HasDerivAt H1 (H2 y) y := by
    intro y hy
    refine ((D1 y hy).sub (((hasDerivAt_id y).div_const 2).mul (D3 y hy))).congr_deriv ?_
    simp only [hH2, id]; ring
  have E3 : ∀ y, 0 < y → HasDerivAt H2 (H3 y) y := by
    intro y hy
    refine ((D3 y hy).neg.add (((hasDerivAt_id y).const_mul (3/4)).mul (D5 y hy))).congr_deriv ?_
    simp only [hH3, id]; ring
  set W : ℝ → ℝ := fun y => 2 * H y * H2 y - (H1 y)^2 + (1/y + 1/y^2) * (H y)^2 with hW
  have W0 : ∀ y, 0 < y → HasDerivAt W 0 y := by
    intro y hy
    have hy0 : y ≠ 0 := hy.ne'
    have q : HasDerivAt (fun y:ℝ => 1/y + 1/y^2) (-1/y^2 - 2/y^3) y := by
      have a := (hasDerivAt_inv hy0)
      have b := (hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy0)
      have c := a.add b
      refine (c.congr_deriv ?_).congr_of_eventuallyEq ?_
      · push_cast; field_simp; ring
      · refine Eventually.of_forall (fun z => ?_); simp
    refine ((((E1 y hy).const_mul 2).mul (E3 y hy)).sub ((E2 y hy).pow 2) |>.add (q.mul ((E1 y hy).pow 2))).congr_deriv ?_
    have o : 1/2 * I1 y - (y+1)/2 * I3 y + 9/4 * y * I5 y - 15/8 * y^2 * I7 y = 0 := hode y hy
    have o2 : 15/8 * y * I7 y = (1/2 * I1 y - (y+1)/2 * I3 y + 9/4 * y * I5 y)/y := by field_simp; linarith
    simp only [hH, hH1, hH2, hH3, Pi.pow_apply]
    rw [o2]; push_cast
    field_simp; ring
  have WL : Tendsto W atTop (𝓝 (n^2)) := by
    have hi : Tendsto (fun x:ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have t := (hi.mul ((((L1.mul L3).const_mul (-2)).add ((L1.mul L5).const_mul (3/2))).sub ((L1.sub (L3.div_const 2)).pow 2) |>.add (L1.pow 2))).add (L1.pow 2)
    rw [zero_mul, zero_add] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    show y⁻¹ * (-2 * (y^(1/2:ℝ) * I1 y * (y^(3/2:ℝ) * I3 y)) + 3/2 * (y^(1/2:ℝ) * I1 y * (y^(5/2:ℝ) * I5 y)) - (y^(1/2:ℝ) * I1 y - y^(3/2:ℝ) * I3 y/2)^2 + (y^(1/2:ℝ) * I1 y)^2) + (y^(1/2:ℝ) * I1 y)^2 = W y
    rw [s3 y hy, s5 y hy]
    have e := s2 y hy
    set s := y^(1/2:ℝ)
    simp only [hW, hH, hH1, hH2]
    have : y ≠ 0 := hy.ne'
    field_simp
    have e2 : s^2 = y := by rw [sq]; exact e
    ring_nf
    simp only [e2]
    ring
  have Wc : ∀ y, 0 < y → W y = n^2 := by
    intro y hy
    have : Tendsto W atTop (𝓝 (W y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with z hz
      exact const_Ioi W W0 y z hy hz
    exact tendsto_nhds_unique this WL
  refine ⟨H, H1, H2, n, npos, ?_, ?_, ?_⟩
  · intro y hy
    have a1 := p1 y hy; have a3 := p3 y hy; have a5 := p5 y hy; have a13 := q13 y hy; have c := cs y hy
    refine ⟨mul_pos hy a1, ?_, E1 y hy, E2 y hy, ?_, Wc y hy⟩
    · simp only [hH1]; nlinarith [mul_pos hy a3]
    · simp only [hH, hH1, hH2]
      have : y^2 * I3 y^2 ≤ y^2 * (I1 y * I5 y) := by gcongr
      nlinarith [mul_pos a13 a13]
  · refine L1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    show y^(1/2:ℝ) * I1 y = y * I1 y / Real.sqrt y
    rw [Real.sqrt_eq_rpow, eq_div_iff (by positivity)]
    have := s2 y hy
    linear_combination (I1 y) * this
  · have := L1.sub (L3.div_const 2)
    rw [show n - n/2 = n/2 by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    show y^(1/2:ℝ) * I1 y - y^(3/2:ℝ) * I3 y / 2 = Real.sqrt y * (I1 y - y/2 * I3 y)
    rw [Real.sqrt_eq_rpow, s3 y hy]; ring


open MeasureTheory Set Filter Topology in
/-- phase data on consecutive zeros -/
lemma phase (H H1 H2 : ℝ → ℝ) (n : ℝ) (hn : 0 < n) (hH : ∀ y, 0 < y → 0 < H y ∧ 0 < H1 y ∧ HasDerivAt H (H1 y) y ∧ HasDerivAt H1 (H2 y) y ∧
    0 < (H1 y)^2 + H y * H2 y ∧ 2 * H y * H2 y - (H1 y)^2 + (1/y + 1/y^2) * (H y)^2 = n^2) :
    ∃ (Θ : ℝ → ℝ) (E : ℝ), (∀ y, 0 < y → HasDerivAt Θ (n / (2 * H y)) y) ∧
      (∀ y, 0 < y → f0 y = 0 → 4 * y * H y * (f1 y)^2 = n^2 * E) ∧
      (∀ α β, 0 < α → α < β → f0 α = 0 → f1 α ≠ 0 → f0 β = 0 → (∀ y, α < y → y < β → f0 y ≠ 0) → Θ β - Θ α = Real.pi) := by
  have hc : ContinuousOn (fun y => n / (2 * H y)) (Ioi 0) := by
    intro y hy
    have h := hH y hy
    exact (continuousAt_const.div (h.2.2.1.continuousAt.const_mul 2) (by have := h.1; positivity)).continuousWithinAt
  set Θ : ℝ → ℝ := fun y => ∫ u in (1:ℝ)..y, n / (2 * H u) with hΘ
  have dΘ : ∀ y, 0 < y → HasDerivAt Θ (n / (2 * H y)) y := by
    intro y hy
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      apply hc.mono
      intro u hu
      rw [mem_uIcc] at hu
      have : (0:ℝ) < u := by rcases hu with h | h <;> linarith [h.1]
      exact this
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioi y hy
    · exact (hc y hy).continuousAt (Ioi_mem_nhds hy)
  set m : ℝ → ℝ := fun y => Real.sqrt (y / H y) with hm
  have mp : ∀ y, 0 < y → 0 < m y := fun y hy => Real.sqrt_pos.2 (div_pos hy (hH y hy).1)
  have m2 : ∀ y, 0 < y → m y ^ 2 = y / H y := fun y hy => Real.sq_sqrt (div_pos hy (hH y hy).1).le
  have dm : ∀ y, 0 < y → HasDerivAt m (m y * (1/(2*y) - H1 y/(2 * H y))) y := by
    intro y hy
    have h := hH y hy
    have hp := h.1
    have hq := div_pos hy hp
    have := ((hasDerivAt_id y).div h.2.2.1 hp.ne').sqrt hq.ne'
    refine this.congr_deriv ?_
    have e := m2 y hy
    have e0 := mp y hy
    show (1 * H y - y * H1 y) / H y^2 / (2 * m y) = _
    rw [div_eq_iff (by positivity)]
    have : m y * (1/(2*y) - H1 y/(2 * H y)) * (2 * m y) = m y^2 * (2 * (1/(2*y) - H1 y/(2 * H y))) := by ring
    rw [this, e]; field_simp
  set s : ℝ → ℝ := fun y => m y * f0 y with hs
  set σ : ℝ → ℝ := fun y => m y * (2/n) * (H y * f1 y + H y / (2*y) * f0 y - f0 y * H1 y / 2) with hσ
  have ds : ∀ y, 0 < y → HasDerivAt s (n / (2 * H y) * σ y) y := by
    intro y hy
    have hp := (hH y hy).1
    refine ((dm y hy).mul (f0_deriv y)).congr_deriv ?_
    simp only [hσ]; field_simp; ring
  have dσ : ∀ y, 0 < y → HasDerivAt σ (-(n / (2 * H y) * s y)) y := by
    intro y hy
    obtain ⟨hp, _, d1, d2, _, hW⟩ := hH y hy
    have dq : HasDerivAt (fun y => H y / (2*y)) ((H1 y * (2*y) - H y * (2*1)) / (2*y)^2) y := d1.div ((hasDerivAt_id y).const_mul 2) (by positivity)
    have D := ((dm y hy).mul_const (2/n)).mul (((d1.mul (f1_deriv y)).add (dq.mul (f0_deriv y))).sub (((f0_deriv y).mul d2).div_const 2))
    refine D.congr_deriv ?_
    have e2 : f2 y = -(f1 y + f0 y/4)/y := by rw [eq_div_iff hy.ne']; linarith [f_ode y]
    have e3 : H2 y = (n^2 + H1 y^2 - (1/y + 1/y^2) * (H y)^2) / (2 * H y) := by rw [eq_div_iff (by positivity)]; linarith
    simp only [hs, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [e2, e3]
    field_simp; ring
  have cE : ∀ y z, 0 < y → 0 < z → s y^2 + σ y^2 = s z^2 + σ z^2 := by
    apply const_Ioi (fun y => s y^2 + σ y^2)
    intro y hy
    refine (((ds y hy).pow 2).add ((dσ y hy).pow 2)).congr_deriv ?_
    push_cast; ring
  refine ⟨Θ, s 1^2 + σ 1^2, dΘ, ?_, ?_⟩
  · intro y hy h0
    rw [← cE y 1 hy one_pos]
    have hp := (hH y hy).1
    have e := m2 y hy
    have : σ y^2 = m y^2 * (2/n)^2 * (H y * f1 y)^2 := by simp only [hσ, h0]; ring
    rw [this, e]; simp only [hs, h0]; field_simp; ring
  · intro α β hα hαβ hα0 hα1 hβ0 hno
    have hβ : 0 < β := hα.trans hαβ
    have sα : s α = 0 := by simp [hs, hα0]
    have σα : σ α ≠ 0 := by
      simp only [hσ, hα0]
      have := mp α hα; have := (hH α hα).1
      simp only [mul_zero, zero_mul, add_zero, zero_div, sub_zero]
      positivity
    have c1 : ∀ y, 0 < y → HasDerivAt (fun y => Real.cos (Θ y - Θ α)) (-Real.sin (Θ y - Θ α) * (n / (2 * H y))) y :=
      fun y hy => ((dΘ y hy).sub_const _).cos
    have c2 : ∀ y, 0 < y → HasDerivAt (fun y => Real.sin (Θ y - Θ α)) (Real.cos (Θ y - Θ α) * (n / (2 * H y))) y :=
      fun y hy => ((dΘ y hy).sub_const _).sin
    have k1 : ∀ y, 0 < y → s y * Real.cos (Θ y - Θ α) - σ y * Real.sin (Θ y - Θ α) = 0 := by
      intro y hy
      have := const_Ioi (fun y => s y * Real.cos (Θ y - Θ α) - σ y * Real.sin (Θ y - Θ α)) (by
        intro y hy
        refine (((ds y hy).mul (c1 y hy)).sub ((dσ y hy).mul (c2 y hy))).congr_deriv ?_
        ring) y α hy hα
      simp only [sα, sub_self, Real.sin_zero] at this
      simpa using this
    have k2 : ∀ y, 0 < y → s y * Real.sin (Θ y - Θ α) + σ y * Real.cos (Θ y - Θ α) = σ α := by
      intro y hy
      have := const_Ioi (fun y => s y * Real.sin (Θ y - Θ α) + σ y * Real.cos (Θ y - Θ α)) (by
        intro y hy
        refine (((ds y hy).mul (c2 y hy)).add ((dσ y hy).mul (c1 y hy))).congr_deriv ?_
        ring) y α hy hα
      simp only [sα, sub_self, Real.sin_zero, Real.cos_zero] at this
      simpa using this
    have k3 : ∀ y, 0 < y → s y = σ α * Real.sin (Θ y - Θ α) := by
      intro y hy
      have a := k1 y hy; have b := k2 y hy; have c := Real.sin_sq_add_cos_sq (Θ y - Θ α)
      linear_combination (Real.cos (Θ y - Θ α)) * a + (Real.sin (Θ y - Θ α)) * b - s y * c
    have Θc : ContinuousOn Θ (Icc α β) := fun y hy => (dΘ y (hα.trans_le hy.1)).continuousAt.continuousWithinAt
    have Θm : Θ α < Θ β := by
      obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope Θ (fun y => n / (2 * H y)) hαβ Θc (fun y hy => dΘ y (hα.trans hy.1))
      have := (hH c (hα.trans hc1.1)).1
      have h3 : 0 < (Θ β - Θ α)/(β - α) := by rw [← hc2]; positivity
      have h4 : 0 < β - α := by linarith
      have := (div_pos_iff_of_pos_right h4).1 h3
      linarith
    have sβ : Real.sin (Θ β - Θ α) = 0 := by
      have := k3 β hβ
      have h2 : s β = 0 := by simp [hs, hβ0]
      rw [h2] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h σα
      · exact h
    have le : Θ β - Θ α ≤ Real.pi := by
      by_contra hcon
      push Not at hcon
      have : Θ α + Real.pi ∈ Ioo (Θ α) (Θ β) := ⟨by linarith [Real.pi_pos], by linarith⟩
      obtain ⟨y, hy, hyΘ⟩ := intermediate_value_Ioo hαβ.le Θc this
      have h1 := k3 y (hα.trans hy.1)
      have h2 : Θ y - Θ α = Real.pi := by linarith
      rw [h2, Real.sin_pi, mul_zero] at h1
      have h3 := mp y (hα.trans hy.1)
      rcases mul_eq_zero.1 h1 with h | h
      · exact h3.ne' h
      · exact hno y hy.1 hy.2 h
    by_contra hne
    have lt := lt_of_le_of_ne le hne
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) lt).ne' sβ

open MeasureTheory Set Filter Topology in
lemma trap (H H1 H2 Θ : ℝ → ℝ) (n : ℝ) (hn : 0 < n) (hH : ∀ y, 0 < y → 0 < H y ∧ 0 < H1 y ∧ HasDerivAt H (H1 y) y ∧ HasDerivAt H1 (H2 y) y ∧
    0 < (H1 y)^2 + H y * H2 y ∧ 2 * H y * H2 y - (H1 y)^2 + (1/y + 1/y^2) * (H y)^2 = n^2)
    (dΘ : ∀ y, 0 < y → HasDerivAt Θ (n / (2 * H y)) y) (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    β - α < (Θ β - Θ α) / n * (H α + H β) := by
  have Θp : ∀ y, α < y → Θ α < Θ y := by
    intro y hy
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope Θ (fun y => n / (2 * H y)) hy
      (fun x hx => (dΘ x (hα.trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx => dΘ x (hα.trans hx.1))
    have := (hH c (hα.trans hc1.1)).1
    have h3 : 0 < (Θ y - Θ α)/(y - α) := by rw [← hc2]; positivity
    have h4 : 0 < y - α := by linarith
    have := (div_pos_iff_of_pos_right h4).1 h3
    linarith
  set B : ℝ → ℝ := fun y => H y - H α - (Θ y - Θ α) * (H y * H1 y) * (2/n) with hB
  have dB : ∀ y, 0 < y → HasDerivAt B (-(Θ y - Θ α) * (H1 y^2 + H y * H2 y) * (2/n)) y := by
    intro y hy
    obtain ⟨hp, _, d1, d2, _, _⟩ := hH y hy
    refine ((d1.sub_const (H α)).sub ((((dΘ y hy).sub_const (Θ α)).mul (d1.mul d2)).mul_const (2/n))).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp; ring
  have Bneg : ∀ y, α < y → B y < 0 := by
    intro y hy
    have : StrictAntiOn B (Icc α y) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx => (dB x (hα.trans_le hx.1)).continuousAt.continuousWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      rw [(dB x (hα.trans hx.1)).deriv]
      have h1 := Θp x hx.1
      have h2 := (hH x (hα.trans hx.1)).2.2.2.2.1
      have : 0 < (Θ x - Θ α) * (H1 x^2 + H x * H2 x) * (2/n) := by
        have : 0 < Θ x - Θ α := by linarith
        positivity
      linarith
    have h := this (left_mem_Icc.2 hy.le) (right_mem_Icc.2 hy.le) hy
    have : B α = 0 := by simp [hB]
    linarith
  set Ψ : ℝ → ℝ := fun y => y - α - (Θ y - Θ α) * (H α + H y) / n with hΨ
  have dΨ : ∀ y, 0 < y → HasDerivAt Ψ (B y / (2 * H y)) y := by
    intro y hy
    obtain ⟨hp, _, d1, d2, _, _⟩ := hH y hy
    refine (((hasDerivAt_id y).sub_const α).sub ((((dΘ y hy).sub_const (Θ α)).mul (d1.const_add (H α))).div_const n)).congr_deriv ?_
    simp only [hB]
    field_simp; ring
  have : StrictAntiOn Ψ (Icc α β) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx => (dΨ x (hα.trans_le hx.1)).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(dΨ x (hα.trans hx.1)).deriv]
    exact div_neg_of_neg_of_pos (Bneg x hx.1) (by have := (hH x (hα.trans hx.1)).1; positivity)
  have h := this (left_mem_Icc.2 hαβ.le) (right_mem_Icc.2 hαβ.le) hαβ
  have h0 : Ψ α = 0 := by simp [hΨ]
  rw [h0] at h
  simp only [hΨ] at h
  have e : (Θ β - Θ α) / n * (H α + H β) = (Θ β - Θ α) * (H α + H β) / n := by ring
  rw [e]; linarith


open MeasureTheory Set Filter Topology in
/-- Toeplitz -/
lemma toep (c : ℕ → ℝ) (ω : ℕ → ℝ → ℝ) (L W : ℝ) (hc : Tendsto c atTop (𝓝 L))
  (h0 : ∀ k x, 0 < x → 0 ≤ ω k x) (hs : ∀ x, 0 < x → Summable (fun k => ω k x))
  (hz : ∀ k, Tendsto (ω k) atTop (𝓝 0)) (hW : Tendsto (fun x => ∑' k, ω k x) atTop (𝓝 W)) :
  (∀ x, 0 < x → Summable (fun k => c k * ω k x)) ∧ Tendsto (fun x => ∑' k, c k * ω k x) atTop (𝓝 (L * W)) := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto c hc).exists_norm_le
  have hB' : ∀ k, |c k| ≤ B := fun k => hB _ (mem_range_self k)
  have s1 : ∀ x, 0 < x → Summable (fun k => c k * ω k x) := by
    intro x hx
    apply Summable.of_norm_bounded ((hs x hx).mul_left B)
    intro k; rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (h0 k x hx)]
    exact mul_le_mul_of_nonneg_right (hB' k) (h0 k x hx)
  refine ⟨s1, ?_⟩
  have key : Tendsto (fun x => ∑' k, (c k - L) * ω k x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hWp : 0 < |W| + 1 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hc) (ε/(2*(|W|+1))) (by positivity)
    have t1 : Tendsto (fun x => ∑ k ∈ Finset.range N, |c k - L| * ω k x) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range N) (fun k _ => (hz k).const_mul (|c k - L|))
      simpa using this
    have e1 : ∀ᶠ x in atTop, ∑ k ∈ Finset.range N, |c k - L| * ω k x < ε/2 := t1.eventually_lt_const (by linarith)
    have e2 : ∀ᶠ x in atTop, ∑' k, ω k x < |W| + 1 := hW.eventually_lt_const (by linarith [le_abs_self W])
    obtain ⟨X, hX⟩ := eventually_atTop.1 ((e1.and e2).and (eventually_gt_atTop 0))
    refine ⟨X, fun x hx => ?_⟩
    obtain ⟨⟨a1, a2⟩, a3⟩ := hX x hx
    have s2 : Summable (fun k => |c k - L| * ω k x) := by
      apply Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (h0 k x a3)) _ ((hs x a3).mul_left (B + |L|))
      intro k
      apply mul_le_mul_of_nonneg_right _ (h0 k x a3)
      calc |c k - L| ≤ |c k| + |L| := abs_sub _ _
        _ ≤ _ := by linarith [hB' k]
    rw [dist_zero_right]
    calc ‖∑' k, (c k - L) * ω k x‖ ≤ ∑' k, |c k - L| * ω k x := by
          apply tsum_of_norm_bounded s2.hasSum
          intro k; rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (h0 k x a3)]
      _ = ∑ k ∈ Finset.range N, |c k - L| * ω k x + ∑' k, |c (k+N) - L| * ω (k+N) x := (s2.sum_add_tsum_nat_add N).symm
      _ ≤ ∑ k ∈ Finset.range N, |c k - L| * ω k x + ε/(2*(|W|+1)) * ∑' k, ω k x := by
          apply add_le_add_right
          have s3 := (summable_nat_add_iff N).2 (hs x a3)
          calc _ ≤ ∑' k, ε/(2*(|W|+1)) * ω (k+N) x := by
                apply ((summable_nat_add_iff N).2 s2).tsum_le_tsum _ (s3.mul_left _)
                intro k
                apply mul_le_mul_of_nonneg_right _ (h0 _ x a3)
                have := hN (k+N) (by omega)
                rw [Real.dist_eq] at this; exact this.le
            _ = ε/(2*(|W|+1)) * ∑' k, ω (k+N) x := tsum_mul_left
            _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have := (hs x a3).sum_add_tsum_nat_add N
                have h5 : 0 ≤ ∑ k ∈ Finset.range N, ω k x := Finset.sum_nonneg (fun k _ => h0 k x a3)
                linarith
      _ < ε/2 + ε/2 := by
          apply add_lt_add_of_lt_of_le a1
          calc _ ≤ ε/(2*(|W|+1)) * (|W|+1) := by gcongr
            _ = ε/2 := by field_simp
      _ = ε := by ring
  have := key.add (hW.const_mul L)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← tsum_mul_left, ← Summable.tsum_add]
  · congr 1; ext k; ring
  · refine ((s1 x hx).sub ((hs x hx).mul_left L)).congr (fun k => by ring)
  · exact (hs x hx).mul_left L

open Filter Topology in
lemma tele (u : ℕ → ℝ) (hu : Antitone u) (h0 : Tendsto u atTop (𝓝 0)) : HasSum (fun k => u k - u (k+1)) (u 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.2 (hu (Nat.le_succ k)))]
  have : ∀ n, ∑ i ∈ Finset.range n, (u i - u (i+1)) = u 0 - u n := fun n => Finset.sum_range_sub' u n
  simp only [this]
  simpa using h0.const_sub (u 0)

open Filter Topology in
lemma xdiv (c : ℝ) : Tendsto (fun x:ℝ => x / (c + x)) atTop (𝓝 1) := by
  have h : Tendsto (fun x:ℝ => 1 - c * (c + x)⁻¹) atTop (𝓝 (1 - c * 0)) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ c tendsto_id)).const_mul c).const_sub 1
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (-c)] with x hx
  have : c + x ≠ 0 := by linarith
  field_simp; ring

open Filter Topology in
lemma final_sum (d : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (ℓ : ℝ) (hd : ∀ k, 0 ≤ d k)
  (h0 : ∀ k x, 0 < x → 0 ≤ w k x) (h1 : ∀ k x, 0 < x → w k x ≤ 1) (hw : ∀ k, Tendsto (w k) atTop (𝓝 1))
  (hs : ∀ x, 0 < x → Summable (fun k => d k * w k x))
  (hl : Tendsto (fun x => ∑' k, d k * w k x) atTop (𝓝 ℓ)) : HasSum d ℓ := by
  have up : ∀ N, ∑ k ∈ Finset.range N, d k ≤ ℓ := by
    intro N
    have t1 : Tendsto (fun x => ∑ k ∈ Finset.range N, d k * w k x) atTop (𝓝 (∑ k ∈ Finset.range N, d k * 1)) :=
      tendsto_finsetSum (Finset.range N) (fun k _ => (hw k).const_mul (d k))
    simp only [mul_one] at t1
    apply le_of_tendsto_of_tendsto t1 hl
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (hs x hx).sum_le_tsum _ (fun k _ => mul_nonneg (hd k) (h0 k x hx))
  have sd : Summable d := summable_of_sum_range_le hd up
  have e : ∑' k, d k = ℓ := by
    apply le_antisymm
    · exact Real.tsum_le_of_sum_range_le hd up
    · apply le_of_tendsto hl
      filter_upwards [eventually_gt_atTop 0] with x hx
      apply (hs x hx).tsum_le_tsum _ sd
      intro k; nlinarith [hd k, h1 k x hx]
  rw [← e]; exact sd.hasSum

open Filter Topology in
lemma seqL (l a : ℕ → ℝ) (μ : ℝ) (hl0 : ∀ k, 0 < l k) (hm : StrictMono l) (hlt : Tendsto l atTop atTop)
  (hinc : ∀ k, μ * (l (k+1) - l k) < a k + a (k+1))
  (hd : Tendsto (fun k => a (k+1) - a k) atTop (𝓝 (Real.pi^2 * μ)))
  (hr : Tendsto (fun k => (l (k+1) - l k)^2 / (l k + l (k+1))) atTop (𝓝 (2 * Real.pi^2)))
  (hq : Tendsto (fun k => (a k + a (k+1)) / (l (k+1) - l k)) atTop (𝓝 μ))
  (hRs : ∀ x, 0 < x → Summable (fun k => a k / (l k + x)^2))
  (hR : Tendsto (fun x => x^2 * (∑' k, a k / (l k + x)^2 - 1/(4*x))) atTop (𝓝 0)) :
  (∀ k, (l (k+1) - l k)/2 < a k + a (k+1)) ∧
  Tendsto (fun i => 2 * (∑ j ∈ Finset.range i, a j) + a i - l i / 2) atTop (𝓝 (Real.pi^2/12)) := by
  have hh : ∀ k, 0 < l (k+1) - l k := fun k => sub_pos.2 (hm (Nat.lt_succ_self k))
  have hP : ∀ k x, 0 < x → 0 < l k + x := fun k x hx => by linarith [hl0 k]
  have hPle : ∀ x k, l k + x ≤ l (k+1) + x := fun x k => by linarith [hh k]
  have hPt : ∀ x, Tendsto (fun k => (l k + x)⁻¹) atTop (𝓝 0) := fun x =>
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ x hlt)
  have hu1 : ∀ x, 0 < x → ∀ n : ℕ, n ≠ 0 → HasSum (fun k => ((l k + x)⁻¹)^n - ((l (k+1) + x)⁻¹)^n) (((l 0 + x)⁻¹)^n) := by
    intro x hx n hn
    apply tele (fun k => ((l k + x)⁻¹)^n)
    · apply antitone_nat_of_succ_le
      intro k
      have := hP k x hx
      have := hP (k+1) x hx
      have := hPle x k
      gcongr
    · have := (hPt x).pow n
      rwa [zero_pow hn] at this
  have hxP : ∀ k, Tendsto (fun x:ℝ => x * (l k + x)⁻¹) atTop (𝓝 1) := fun k => by
    simpa [div_eq_mul_inv] using xdiv (l k)
  -- s2
  set r : ℕ → ℝ := fun k => (l (k+1) - l k)^2 / (l k + l (k+1)) with hrdef
  have hr0 : ∀ k, 0 ≤ r k := fun k => div_nonneg (sq_nonneg _) (by linarith [hl0 k, hl0 (k+1)])
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto r hr).exists_norm_le
  have hB' : ∀ k, r k ≤ B := fun k => (le_abs_self _).trans (hB _ (Set.mem_range_self k))
  have hB0 : 0 ≤ B := (hr0 0).trans (hB' 0)
  have hhr : ∀ k, (l (k+1) - l k)^2 = r k * (l k + l (k+1)) := by
    intro k; simp only [hrdef]; have := hl0 k; have := hl0 (k+1); field_simp
  set q2 : ℕ → ℝ → ℝ := fun k x => (l (k+1) - l k) * ((l k + x)⁻¹)^2 * ((l (k+1) + x)⁻¹)^2 with hq2
  have q2nn : ∀ k x, 0 < x → 0 ≤ q2 k x := by
    intro k x hx; have := hh k; have := hP k x hx; have := hP (k+1) x hx; simp only [hq2]; positivity
  have cub : ∀ k x, 0 < x → ((l k + x)⁻¹)^3 - ((l (k+1) + x)⁻¹)^3 = q2 k x * (3 + (l (k+1) - l k)^2 * (l k + x)⁻¹ * (l (k+1) + x)⁻¹) := by
    intro k x hx
    have := (hP k x hx).ne'
    have := (hP (k+1) x hx).ne'
    simp only [hq2]; field_simp; ring
  have cub1 : ∀ k x, 0 < x → 3 * q2 k x ≤ ((l k + x)⁻¹)^3 - ((l (k+1) + x)⁻¹)^3 := by
    intro k x hx; rw [cub k x hx]
    have h1 := hP k x hx; have h2 := hP (k+1) x hx
    have : 0 ≤ (l (k+1) - l k)^2 * (l k + x)⁻¹ * (l (k+1) + x)⁻¹ := by positivity
    nlinarith [q2nn k x hx]
  have cub2 : ∀ k x, 0 < x → ((l k + x)⁻¹)^3 - ((l (k+1) + x)⁻¹)^3 ≤ (3 + 2*B/x) * q2 k x := by
    intro k x hx; rw [cub k x hx, mul_comm]
    have h1 := hP k x hx; have h2 := hP (k+1) x hx
    apply mul_le_mul_of_nonneg_right _ (q2nn k x hx)
    apply add_le_add_right
    rw [hhr]
    have h3 : (l k + l (k+1)) * (l k + x)⁻¹ * (l (k+1) + x)⁻¹ ≤ 2 / x := by
      rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx]
      nlinarith [hl0 k, hl0 (k+1), mul_pos (hl0 k) (hl0 (k+1)), mul_pos (hl0 k) hx, mul_pos (hl0 (k+1)) hx]
    have h4 : 0 ≤ (l k + l (k+1)) * (l k + x)⁻¹ * (l (k+1) + x)⁻¹ := by
      have := hl0 k; have := hl0 (k+1); positivity
    calc _ = r k * ((l k + l (k+1)) * (l k + x)⁻¹ * (l (k+1) + x)⁻¹) := by ring
      _ ≤ B * (2/x) := mul_le_mul (hB' k) h3 h4 hB0
      _ = _ := by ring
  have q2s : ∀ x, 0 < x → Summable (fun k => q2 k x) := by
    intro x hx
    apply Summable.of_nonneg_of_le (fun k => q2nn k x hx) _ (hu1 x hx 3 (by norm_num)).summable
    intro k; linarith [cub1 k x hx, q2nn k x hx]
  have q2a : ∀ x, 0 < x → 3 * ∑' k, q2 k x ≤ ((l 0 + x)⁻¹)^3 := by
    intro x hx
    rw [← tsum_mul_left, ← (hu1 x hx 3 (by norm_num)).tsum_eq]
    exact ((q2s x hx).mul_left 3).tsum_le_tsum (fun k => cub1 k x hx) (hu1 x hx 3 (by norm_num)).summable
  have q2b : ∀ x, 0 < x → ((l 0 + x)⁻¹)^3 ≤ (3 + 2*B/x) * ∑' k, q2 k x := by
    intro x hx
    rw [← tsum_mul_left, ← (hu1 x hx 3 (by norm_num)).tsum_eq]
    exact (hu1 x hx 3 (by norm_num)).summable.tsum_le_tsum (fun k => cub2 k x hx) ((q2s x hx).mul_left _)
  have q2lim : Tendsto (fun x => x^3 * ∑' k, q2 k x) atTop (𝓝 (1/3)) := by
    have hx3 := (hxP 0).pow 3
    have hBx : Tendsto (fun x:ℝ => 3 + 2*B/x) atTop (𝓝 (3 + 0)) := (tendsto_const_nhds.div_atTop tendsto_id).const_add 3
    have lo := hx3.div hBx (by norm_num)
    have hi := hx3.div_const 3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lo) (by simpa using hi) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have := q2b x hx
      show (x * (l 0 + x)⁻¹)^3 / (3 + 2*B/x) ≤ _
      rw [div_le_iff₀ (by positivity), mul_pow]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ x^3)
      linarith
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have := q2a x hx
      rw [le_div_iff₀ (by norm_num), mul_pow]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ x^3)
      linarith
  -- weights
  set w1 : ℕ → ℝ → ℝ := fun k x => x^2 * (((l k + x)⁻¹)^2 - ((l (k+1) + x)⁻¹)^2) with hw1
  set w2 : ℕ → ℝ → ℝ := fun k x => x^2 * (l k + l (k+1)) * q2 k x with hw2
  have w12 : ∀ k x, 0 < x → w2 k x = w1 k x - 2 * x^3 * q2 k x := by
    intro k x hx
    have := (hP k x hx).ne'
    have := (hP (k+1) x hx).ne'
    simp only [hw1, hw2, hq2]; field_simp; ring
  have w2nn : ∀ k x, 0 < x → 0 ≤ w2 k x := by
    intro k x hx; have := q2nn k x hx; have := hl0 k; have := hl0 (k+1); simp only [hw2]; positivity
  have w2le : ∀ k x, 0 < x → w2 k x ≤ w1 k x := by
    intro k x hx; rw [w12 k x hx]; have := q2nn k x hx; have : 0 ≤ 2 * x^3 * q2 k x := by positivity
    linarith
  have w1nn : ∀ k x, 0 < x → 0 ≤ w1 k x := fun k x hx => (w2nn k x hx).trans (w2le k x hx)
  have w1s : ∀ x, 0 < x → HasSum (fun k => w1 k x) (x^2 * ((l 0 + x)⁻¹)^2) := fun x hx => (hu1 x hx 2 (by norm_num)).mul_left _
  have w2s : ∀ x, 0 < x → Summable (fun k => w2 k x) := fun x hx =>
    Summable.of_nonneg_of_le (fun k => w2nn k x hx) (fun k => w2le k x hx) (w1s x hx).summable
  have w1z : ∀ k, Tendsto (w1 k) atTop (𝓝 0) := by
    intro k
    have := ((hxP k).pow 2).sub ((hxP (k+1)).pow 2)
    simp only [one_pow, sub_self] at this
    refine this.congr (fun x => ?_)
    simp only [hw1]; ring
  have w2z : ∀ k, Tendsto (w2 k) atTop (𝓝 0) := by
    intro k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (w1z k) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx using w2nn k x hx
    · filter_upwards [eventually_gt_atTop 0] with x hx using w2le k x hx
  have w1W : Tendsto (fun x => ∑' k, w1 k x) atTop (𝓝 1) := by
    have := (hxP 0).pow 2
    rw [one_pow] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [(w1s x hx).tsum_eq]; ring
  have w2W : Tendsto (fun x => ∑' k, w2 k x) atTop (𝓝 (1/3)) := by
    have := w1W.sub (q2lim.const_mul 2)
    rw [show (1:ℝ) - 2 * (1/3) = 1/3 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← mul_assoc, ← tsum_mul_left, ← (w1s x hx).summable.tsum_sub ((q2s x hx).mul_left _)]
    congr 1; ext k; rw [w12 k x hx]
  obtain ⟨A1s, A1⟩ := toep _ w1 _ _ hd w1nn (fun x hx => (w1s x hx).summable) w1z w1W
  obtain ⟨A2s, A2⟩ := toep _ w2 _ _ hr w2nn w2s w2z w2W
  -- trapezoid of phi
  set w3 : ℕ → ℝ → ℝ := fun k x => (l (k+1) - l k) * (((l k + x)⁻¹)^2 + ((l (k+1) + x)⁻¹)^2) / 2 with hw3
  have w3e : ∀ k x, 0 < x → w3 k x = ((l k + x)⁻¹)^1 - ((l (k+1) + x)⁻¹)^1 + (r k * w2 k x) / (2 * x^2) := by
    intro k x hx
    have h1 : r k * w2 k x = x^2 * (l (k+1) - l k)^2 * q2 k x := by rw [hhr]; simp only [hw2]; ring
    rw [h1]
    have := (hP k x hx).ne'
    have := (hP (k+1) x hx).ne'
    simp only [hw3, hq2]; field_simp; ring
  have w3s : ∀ x, 0 < x → HasSum (fun k => w3 k x) (((l 0 + x)⁻¹)^1 + (∑' k, r k * w2 k x) / (2*x^2)) := by
    intro x hx
    have := (hu1 x hx 1 (by norm_num)).add ((A2s x hx).hasSum.div_const (2*x^2))
    refine this.congr_fun ?_ |> fun h => h
    intro k; exact w3e k x hx
  -- main identity
  set R : ℝ → ℝ := fun x => ∑' k, a k / (l k + x)^2 with hRdef
  have main : ∀ x, 0 < x → HasSum (fun k => (a k + a (k+1)) * (((l k + x)⁻¹)^2 + ((l (k+1) + x)⁻¹)^2) / 2)
      (2 * R x - a 0 * ((l 0 + x)⁻¹)^2 + (∑' k, (a (k+1) - a k) * w1 k x) / (2 * x^2)) := by
    intro x hx
    have h1 := (hRs x hx).hasSum
    have h2 := (hasSum_nat_add_iff' 1).2 h1
    have h3 := (h1.add h2).add ((A1s x hx).hasSum.div_const (2*x^2))
    simp only [Finset.sum_range_one] at h3
    have e : 2 * R x - a 0 * ((l 0 + x)⁻¹)^2 + (∑' k, (a (k+1) - a k) * w1 k x) / (2 * x^2) =
      ∑' k, a k / (l k + x)^2 + (∑' k, a k / (l k + x)^2 - a 0 / (l 0 + x)^2) + (∑' k, (a (k+1) - a k) * w1 k x) / (2 * x^2) := by
      simp only [hRdef]; rw [inv_pow, div_eq_mul_inv (a 0)]; ring
    rw [e]
    refine h3.congr_fun ?_
    intro k
    have := (hP k x hx).ne'
    have := (hP (k+1) x hx).ne'
    simp only [hw1]; field_simp; ring
  have hinv : Tendsto (fun x:ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- mu = 1/2
  have A3 : Tendsto (fun x => ∑' k, ((a k + a (k+1)) / (l (k+1) - l k)) * (x * w3 k x)) atTop (𝓝 (μ * 1)) := by
    refine (toep _ (fun k x => x * w3 k x) _ _ hq ?_ ?_ ?_ ?_).2
    · intro k x hx
      have := hh k; have := hP k x hx; have := hP (k+1) x hx; simp only [hw3]; positivity
    · intro x hx; exact (w3s x hx).summable.mul_left x
    · intro k
      have := ((hxP k).sub (hxP (k+1))).add (((w2z k).const_mul (r k / 2)).mul hinv)
      simp only [sub_self, mul_zero, add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [w3e k x hx]; field_simp
    · have := (hxP 0).add ((A2.mul hinv).div_const 2)
      simp only [mul_zero, zero_div, add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [tsum_mul_left, (w3s x hx).tsum_eq]; field_simp
  have mu : μ = 1/2 := by
    have h1 : Tendsto (fun x => 2 * (x^2 * (R x - 1/(4*x))) * x⁻¹ + 1/2 - a 0 * (x * (l 0 + x)⁻¹)^2 * x⁻¹ + (∑' k, (a (k+1) - a k) * w1 k x) * x⁻¹ / 2) atTop
        (𝓝 (2 * 0 * 0 + 1/2 - a 0 * 1^2 * 0 + (Real.pi^2 * μ * 1) * 0 / 2)) :=
      ((((hR.const_mul 2).mul hinv).add_const (1/2)).sub ((((hxP 0).pow 2).const_mul (a 0)).mul hinv)).add ((A1.mul hinv).div_const 2)
    have h2 : Tendsto (fun x => ∑' k, ((a k + a (k+1)) / (l (k+1) - l k)) * (x * w3 k x)) atTop
        (𝓝 (2 * 0 * 0 + 1/2 - a 0 * 1^2 * 0 + (Real.pi^2 * μ * 1) * 0 / 2)) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have h3 := (main x hx).mul_left x
      have h4 : (fun k => ((a k + a (k+1)) / (l (k+1) - l k)) * (x * w3 k x)) = fun k => x * ((a k + a (k+1)) * (((l k + x)⁻¹)^2 + ((l (k+1) + x)⁻¹)^2) / 2) := by
        ext k; have := (hh k).ne'; simp only [hw3]; field_simp
      rw [h4, h3.tsum_eq]
      have := (hP 0 x hx).ne'
      field_simp; ring
    have := tendsto_nhds_unique A3 h2
    linarith
  subst mu
  have hinc' : ∀ k, (l (k+1) - l k)/2 < a k + a (k+1) := fun k => by linarith [hinc k]
  refine ⟨hinc', ?_⟩
  set d : ℕ → ℝ := fun k => a k + a (k+1) - (l (k+1) - l k)/2 with hdd
  have G : ∀ x, 0 < x → HasSum (fun k => d k * (x^2 * (((l k + x)⁻¹)^2 + ((l (k+1) + x)⁻¹)^2) / 2))
     (x^2 * (2 * R x - a 0 * ((l 0 + x)⁻¹)^2 + (∑' k, (a (k+1) - a k) * w1 k x) / (2 * x^2)) - x^2 / 2 * (((l 0 + x)⁻¹)^1 + (∑' k, r k * w2 k x) / (2*x^2))) := by
    intro x hx
    refine (((main x hx).mul_left (x^2)).sub ((w3s x hx).mul_left (x^2/2))).congr_fun ?_
    intro k; simp only [hdd, hw3]; ring
  have Gl : HasSum d (l 0 / 2 - a 0 + Real.pi^2/12) := by
    apply final_sum d (fun k x => x^2 * (((l k + x)⁻¹)^2 + ((l (k+1) + x)⁻¹)^2) / 2) _ (fun k => by simp only [hdd]; linarith [hinc' k])
    · intro k x hx; have := hP k x hx; have := hP (k+1) x hx; positivity
    · intro k x hx
      have b : ∀ j, x * (l j + x)⁻¹ ≤ 1 := by
        intro j; rw [← div_eq_mul_inv, div_le_one (hP j x hx)]; linarith [hl0 j]
      have b0 : ∀ j, 0 ≤ x * (l j + x)⁻¹ := by
        intro j; have := hP j x hx; positivity
      have e1 := pow_le_one₀ (n := 2) (b0 k) (b k)
      have e2 := pow_le_one₀ (n := 2) (b0 (k+1)) (b (k+1))
      rw [mul_pow] at e1 e2
      linarith
    · intro k
      have := (((hxP k).pow 2).add ((hxP (k+1)).pow 2)).div_const 2
      rw [show ((1:ℝ)^2 + 1^2)/2 = 1 by norm_num] at this
      refine this.congr (fun x => by ring)
    · intro x hx; exact (G x hx).summable
    · have h1 := (((hR.const_mul 2).add ((hxP 0).const_mul (l 0 / 2))).sub (((hxP 0).pow 2).const_mul (a 0))).add ((A1.div_const 2).sub (A2.div_const 4))
      have e : 2 * 0 + l 0 / 2 * 1 - a 0 * 1^2 + (Real.pi^2 * (1/2) * 1 / 2 - 2 * Real.pi^2 * (1/3) / 4) = l 0 / 2 - a 0 + Real.pi^2/12 := by ring
      rw [e] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [(G x hx).tsum_eq]
      have := (hP 0 x hx).ne'
      field_simp; ring
  have h5 := Gl.tendsto_sum_nat.const_add (a 0 - l 0 / 2)
  rw [show a 0 - l 0 / 2 + (l 0 / 2 - a 0 + Real.pi^2/12) = Real.pi^2/12 by ring] at h5
  refine h5.congr (fun n => ?_)
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]; simp only [hdd]; ring


lemma K_from_C (a l S T : ℕ → ℝ) (L : ℝ) (ha : ∀ i, 0 < a i)
  (hS : ∀ i, S i = ∑ j ∈ Finset.range i, a j) (hT : ∀ i, T i = ∑ j ∈ Finset.range i, l j * a j)
  (h0 : 0 < 2 * S 0 + a 0 - l 0 / 2) (hm : StrictMono (fun i => 2 * S i + a i - l i / 2))
  (hL : Filter.Tendsto (fun i => 2 * S i + a i - l i / 2) Filter.atTop (nhds L))
  (hSinf : Filter.Tendsto S Filter.atTop Filter.atTop) :
  (∀ i, 0 < S (i+1) - T (i+1) / (2 * S (i+1))) ∧ StrictMono (fun i => S (i+1) - T (i+1) / (2 * S (i+1))) ∧
  Filter.Tendsto (fun i => S (i+1) - T (i+1) / (2 * S (i+1))) Filter.atTop (nhds L) := by
  set c := fun i => 2 * S i + a i - l i / 2 with hc
  set U : ℕ → ℝ := fun i => ∑ j ∈ Finset.range i, a j * c j with hU
  have Ss : ∀ i, S (i+1) = S i + a i := by intro i; rw [hS, hS, Finset.sum_range_succ]
  have Ts : ∀ i, T (i+1) = T i + l i * a i := by intro i; rw [hT, hT, Finset.sum_range_succ]
  have Us : ∀ i, U (i+1) = U i + a i * c i := by intro i; simp only [hU]; rw [Finset.sum_range_succ]
  have S0 : S 0 = 0 := by rw [hS]; simp
  have T0 : T 0 = 0 := by rw [hT]; simp
  have U0 : U 0 = 0 := by simp [hU]
  have Snn : ∀ i, 0 ≤ S i := by intro i; rw [hS]; exact Finset.sum_nonneg (fun j _ => (ha j).le)
  have Sp : ∀ i, 0 < S (i+1) := by intro i; rw [Ss]; linarith [Snn i, ha i]
  have e : ∀ i, T i = 2 * S i ^2 - 2 * U i := by
    intro i; induction i with
    | zero => rw [S0, T0, U0]; ring
    | succ i ih => rw [Ts, Ss, Us, ih]; simp only [hc]; ring
  have ek : ∀ i, S (i+1) - T (i+1) / (2 * S (i+1)) = U (i+1) / S (i+1) := by
    intro i; rw [e]; have := Sp i; field_simp; ring
  simp only [ek]
  have cp : ∀ i, 0 < c i := fun i => lt_of_lt_of_le h0 (hm.monotone (Nat.zero_le i))
  have Up : ∀ i, 0 < U (i+1) := by
    intro i; simp only [hU]; exact Finset.sum_pos (fun j _ => mul_pos (ha j) (cp j)) ⟨0, by simp⟩
  have Ulc : ∀ i, U (i+1) ≤ c i * S (i+1) := by
    intro i; simp only [hU]; rw [hS, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have : c j ≤ c i := hm.monotone (by simp at hj; omega)
    nlinarith [ha j]
  refine ⟨fun i => div_pos (Up i) (Sp i), strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro i
    rw [div_lt_div_iff₀ (Sp i) (Sp (i+1)), Us (i+1), Ss (i+1)]
    have h1 := Ulc i
    have h2 : c i < c (i+1) := hm (Nat.lt_succ_self i)
    have h3 := ha (i+1)
    have : U (i+1) < c (i+1) * S (i+1) := by nlinarith [Sp i]
    nlinarith
  · have cL : ∀ i, c i ≤ L := fun i => hm.monotone.ge_of_tendsto hL i
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hL) (ε/2) (by linarith)
    have low : ∀ i, N ≤ i → (L - ε/2) * (S i - S N) ≤ U i - U N := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        rw [Us, Ss]
        have := hN i hi
        rw [Real.dist_eq, abs_lt] at this
        have h3 := ha i
        have : L - ε/2 ≤ c i := by linarith [this.1]
        nlinarith
    obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.1 hSinf) (4 * (|L - ε/2| * S N + 1)/ε)
    refine ⟨max N M, fun i hi => ?_⟩
    have hi1 : N ≤ i+1 := by have := le_max_left N M; omega
    have hi2 : M ≤ i+1 := by have := le_max_right N M; omega
    have l1 := low (i+1) hi1
    have l2 := hM (i+1) hi2
    have l3 := Ulc i
    have l4 := cL i
    have hs := Sp i
    have hUN : 0 ≤ U N := by simp only [hU]; exact Finset.sum_nonneg (fun j _ => (mul_pos (ha j) (cp j)).le)
    rw [div_le_iff₀ hε] at l2
    rw [Real.dist_eq, abs_lt]
    have l5 : (L - ε/2) * S N ≤ |L - ε/2| * S N := mul_le_mul_of_nonneg_right (le_abs_self _) (Snn N)
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hs]; nlinarith


noncomputable def ph (c r : ℝ) : ℝ := f0 (c * r^2)
noncomputable def pg (c r : ℝ) : ℝ := 2 * c * r^2 * f1 (c * r^2)
def Sol (v p w : ℝ → ℝ) : Prop := (∀ r, 0 < r → HasDerivAt v (p r / r) r) ∧ (∀ r, 0 < r → HasDerivAt p (-(r * w r)) r)
def Good (v : ℝ → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ 1 → |v r| ≤ C / Real.sqrt (Real.sqrt r)
def GoodP (v : ℝ → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ 1 → |v r| ≤ C * Real.sqrt r
def Cl (v : ℝ → ℝ) : Prop := (∀ r, 0 < r → ContinuousAt v r) ∧ Good v

lemma f0_cont : Continuous f0 := continuous_iff_continuousAt.2 (fun y => (f0_deriv y).continuousAt)
lemma f1_cont : Continuous f1 := continuous_iff_continuousAt.2 (fun y => (f1_deriv y).continuousAt)
lemma ph_cont (c : ℝ) : Continuous (ph c) := f0_cont.comp (by fun_prop)
lemma pg_cont (c : ℝ) : Continuous (pg c) := by
  have := f1_cont.comp (by fun_prop : Continuous (fun r:ℝ => c * r^2))
  exact (by fun_prop : Continuous (fun r:ℝ => 2 * c * r^2)).mul this
lemma ph_sol (c : ℝ) : Sol (ph c) (pg c) (fun r => c * ph c r) := by
  have h : ∀ r:ℝ, HasDerivAt (fun r:ℝ => c * r^2) (c * (2 * r)) r := by
    intro r; refine ((hasDerivAt_pow 2 r).const_mul c).congr_deriv ?_; push_cast; ring
  constructor
  · intro r hr
    refine ((f0_deriv (c*r^2)).comp r (h r)).congr_deriv ?_
    unfold pg; field_simp
  · intro r hr
    refine (((h r).const_mul 2).mul ((f1_deriv (c*r^2)).comp r (h r))).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => ?_)) |>.congr_deriv ?_
    · simp only [pg, Pi.mul_apply, Function.comp]; ring
    · have := f_ode (c*r^2)
      simp only [ph, Function.comp]
      linear_combination (4 * c * r) * this
lemma Sol.sub {v p w v' p' w' : ℝ → ℝ} (h : Sol v p w) (h' : Sol v' p' w') : Sol (fun r => v r - v' r) (fun r => p r - p' r) (fun r => w r - w' r) := by
  constructor
  · intro r hr; exact ((h.1 r hr).sub (h'.1 r hr)).congr_deriv (by ring)
  · intro r hr; exact ((h.2 r hr).sub (h'.2 r hr)).congr_deriv (by ring)
lemma Sol.add {v p w v' p' w' : ℝ → ℝ} (h : Sol v p w) (h' : Sol v' p' w') : Sol (fun r => v r + v' r) (fun r => p r + p' r) (fun r => w r + w' r) := by
  constructor
  · intro r hr; exact ((h.1 r hr).add (h'.1 r hr)).congr_deriv (by ring)
  · intro r hr; exact ((h.2 r hr).add (h'.2 r hr)).congr_deriv (by ring)
lemma Sol.smul {v p w : ℝ → ℝ} (a : ℝ) (h : Sol v p w) : Sol (fun r => a * v r) (fun r => a * p r) (fun r => a * w r) := by
  constructor
  · intro r hr; exact ((h.1 r hr).const_mul a).congr_deriv (by ring)
  · intro r hr; exact ((h.2 r hr).const_mul a).congr_deriv (by ring)
lemma Sol.zero : Sol (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  constructor
  · intro r hr; exact (hasDerivAt_const r (0:ℝ)).congr_deriv (by simp)
  · intro r hr; exact (hasDerivAt_const r (0:ℝ)).congr_deriv (by simp)
lemma Sol.sum {v p w : ℕ → ℝ → ℝ} (h : ∀ i, Sol (v i) (p i) (w i)) (n : ℕ) :
    Sol (fun r => ∑ i ∈ Finset.range n, v i r) (fun r => ∑ i ∈ Finset.range n, p i r) (fun r => ∑ i ∈ Finset.range n, w i r) := by
  induction n with
  | zero => simpa using Sol.zero
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)
lemma Sol.cont {v p w : ℝ → ℝ} (h : Sol v p w) : ∀ r, 0 < r → ContinuousAt v r := fun r hr => (h.1 r hr).continuousAt

lemma Good.add {v w : ℝ → ℝ} (h : Good v) (h' : Good w) : Good (fun r => v r + w r) := by
  obtain ⟨C, hC, h⟩ := h; obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C + D, by positivity, fun r h0 h1 => (abs_add_le _ _).trans ?_⟩
  rw [add_div]; exact add_le_add (h r h0 h1) (h' r h0 h1)
lemma Good.smul {v : ℝ → ℝ} (a : ℝ) (h : Good v) : Good (fun r => a * v r) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨|a| * C, by positivity, fun r h0 h1 => ?_⟩
  rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (h r h0 h1) (abs_nonneg a)
lemma GoodP.add {v w : ℝ → ℝ} (h : GoodP v) (h' : GoodP w) : GoodP (fun r => v r + w r) := by
  obtain ⟨C, hC, h⟩ := h; obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C + D, by positivity, fun r h0 h1 => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h r h0 h1) (h' r h0 h1)
lemma GoodP.smul {v : ℝ → ℝ} (a : ℝ) (h : GoodP v) : GoodP (fun r => a * v r) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨|a| * C, by positivity, fun r h0 h1 => ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h r h0 h1) (abs_nonneg a)
lemma GoodP.sum {v : ℕ → ℝ → ℝ} (h : ∀ i, GoodP (v i)) (n : ℕ) : GoodP (fun r => ∑ i ∈ Finset.range n, v i r) := by
  induction n with
  | zero => exact ⟨0, le_refl _, fun r _ _ => by simp⟩
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)
lemma Cl.add {v w : ℝ → ℝ} (h : Cl v) (h' : Cl w) : Cl (fun r => v r + w r) :=
  ⟨fun r hr => (h.1 r hr).add (h'.1 r hr), h.2.add h'.2⟩
lemma Cl.smul {v : ℝ → ℝ} (a : ℝ) (h : Cl v) : Cl (fun r => a * v r) :=
  ⟨fun r hr => (h.1 r hr).const_mul a, h.2.smul a⟩
lemma Cl.sum {v : ℕ → ℝ → ℝ} (h : ∀ i, Cl (v i)) (n : ℕ) : Cl (fun r => ∑ i ∈ Finset.range n, v i r) := by
  induction n with
  | zero => exact ⟨fun r _ => by simp only [Finset.range_zero, Finset.sum_empty]; exact continuousAt_const, 0, le_refl _, fun r _ _ => by simp⟩
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)

lemma ss_pos {r : ℝ} (h : 0 < r) : 0 < Real.sqrt (Real.sqrt r) := Real.sqrt_pos.2 (Real.sqrt_pos.2 h)
lemma ss_le {r : ℝ} (h1 : r ≤ 1) : Real.sqrt (Real.sqrt r) ≤ 1 := by
  exact Real.sqrt_le_one.2 (Real.sqrt_le_one.2 h1)
lemma ss2 {r : ℝ} (h : 0 < r) : Real.sqrt r = Real.sqrt (Real.sqrt r)^2 := (Real.sq_sqrt (Real.sqrt_nonneg r)).symm
lemma ss4 {r : ℝ} (h : 0 < r) : r = Real.sqrt (Real.sqrt r)^4 := by
  have := Real.sq_sqrt h.le
  rw [show Real.sqrt (Real.sqrt r)^4 = (Real.sqrt (Real.sqrt r)^2)^2 by ring, ← ss2 h, this]

open Set in
lemma bdd01 (v : ℝ → ℝ) (h : Continuous v) : ∃ C, 0 ≤ C ∧ ∀ r, 0 ≤ r → r ≤ 1 → |v r| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) h.continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun r h0 h1 => hC r ⟨h0, h1⟩⟩
lemma good_of_cont (v : ℝ → ℝ) (h : Continuous v) : Good v := by
  obtain ⟨C, h0, hC⟩ := bdd01 v h
  refine ⟨C, h0, fun r hr h1 => (hC r hr.le h1).trans ?_⟩
  rw [le_div_iff₀ (ss_pos hr)]; nlinarith [ss_le h1]
lemma ph_cl (c : ℝ) : Cl (ph c) := ⟨fun r _ => (ph_cont c).continuousAt, good_of_cont _ (ph_cont c)⟩
lemma pg_bd (c : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r, 0 ≤ r → r ≤ 1 → |pg c r| ≤ C * r^2 := by
  obtain ⟨C, h0, hC⟩ := bdd01 (fun r => 2 * c * f1 (c*r^2)) (by have := f1_cont; fun_prop)
  refine ⟨C, h0, fun r hr h1 => ?_⟩
  have := hC r hr h1
  have e : pg c r = (2 * c * f1 (c*r^2)) * r^2 := by unfold pg; ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg r)
lemma pg_good (c : ℝ) : GoodP (pg c) := by
  obtain ⟨C, h0, hC⟩ := pg_bd c
  refine ⟨C, h0, fun r hr h1 => (hC r hr.le h1).trans ?_⟩
  have : r^2 ≤ Real.sqrt r := by
    have a := Real.sq_sqrt hr.le
    have b : Real.sqrt r ≤ 1 := Real.sqrt_le_one.2 h1
    have c := Real.sqrt_nonneg r
    calc r^2 ≤ r := by nlinarith
      _ = Real.sqrt r^2 := a.symm
      _ ≤ _ := by nlinarith
  gcongr

-- limits at 0
open Filter Topology in
lemma lim_mul_sq {v p : ℝ → ℝ} (hv : Good v) (hp : GoodP p) : Tendsto (fun r => v r * p r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := hv; obtain ⟨D, hD, h'⟩ := hp
  have t : Tendsto (fun r => C * D * Real.sqrt (Real.sqrt r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have : Continuous (fun r => C * D * Real.sqrt (Real.sqrt r)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ t
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
  rw [Real.norm_eq_abs, abs_mul]
  have s := ss_pos hr.1
  calc _ ≤ C / Real.sqrt (Real.sqrt r) * (D * Real.sqrt r) := mul_le_mul (h r hr.1 hr.2.le) (h' r hr.1 hr.2.le) (abs_nonneg _) (by positivity)
    _ = _ := by nth_rw 2 [ss2 hr.1]; field_simp
lemma good_r {v : ℝ → ℝ} (hv : Good v) : GoodP (fun r => r * v r) := by
  obtain ⟨C, hC, h⟩ := hv
  refine ⟨C, hC, fun r h0 h1 => ?_⟩
  have s := ss_pos h0
  have s1 := ss_le h1
  rw [abs_mul, abs_of_pos h0]
  calc _ ≤ r * (C / Real.sqrt (Real.sqrt r)) := mul_le_mul_of_nonneg_left (h r h0 h1) h0.le
    _ = C * Real.sqrt (Real.sqrt r)^3 := by nth_rw 1 [ss4 h0]; field_simp
    _ ≤ C * Real.sqrt (Real.sqrt r)^2 := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact pow_le_pow_of_le_one s.le s1 (by norm_num)
    _ = _ := by rw [← ss2 h0]

noncomputable def ip (v w : ℝ → ℝ) : ℝ := ∫ r in (0:ℝ)..1, r * v r * w r
open Set Filter Topology MeasureTheory in
lemma ig_cont {v w : ℝ → ℝ} (hv : Cl v) (hw : Cl w) : ContinuousOn (fun r => r * v r * w r) (Ici 0) := by
  intro r hr
  rcases (show (0:ℝ) ≤ r from hr).eq_or_lt with h | h
  · rw [← h, ← continuousWithinAt_diff_self, show Ici (0:ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]]
    show Tendsto _ _ _
    simp only [zero_mul]
    refine (lim_mul_sq hw.2 (good_r hv.2)).congr (fun r => by ring)
  · exact ((continuousAt_id.mul (hv.1 r h)).mul (hw.1 r h)).continuousWithinAt
open Set Filter Topology MeasureTheory in
lemma ig_int {v w : ℝ → ℝ} (hv : Cl v) (hw : Cl w) (b : ℝ) (hb : 0 ≤ b) : IntervalIntegrable (fun r => r * v r * w r) volume 0 b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hb]
  exact (ig_cont hv hw).mono Icc_subset_Ici_self
lemma ip_comm (v w : ℝ → ℝ) : ip v w = ip w v := by unfold ip; congr 1; ext r; ring
lemma ip_add {v v' w : ℝ → ℝ} (hv : Cl v) (hv' : Cl v') (hw : Cl w) : ip (fun r => v r + v' r) w = ip v w + ip v' w := by
  unfold ip; rw [← intervalIntegral.integral_add (ig_int hv hw 1 zero_le_one) (ig_int hv' hw 1 zero_le_one)]; congr 1; ext r; ring
lemma ip_smul (a : ℝ) (v w : ℝ → ℝ) : ip (fun r => a * v r) w = a * ip v w := by
  unfold ip; rw [← intervalIntegral.integral_const_mul]; congr 1; ext r; ring
lemma ip_sum {v : ℕ → ℝ → ℝ} (hv : ∀ i, Cl (v i)) {w : ℝ → ℝ} (hw : Cl w) (n : ℕ) :
    ip (fun r => ∑ i ∈ Finset.range n, v i r) w = ∑ i ∈ Finset.range n, ip (v i) w := by
  induction n with
  | zero => simp [ip]
  | succ n ih => simp only [Finset.sum_range_succ]; rw [ip_add (Cl.sum hv n) (hv n) hw, ih]
lemma ip_self_nonneg (v : ℝ → ℝ) : 0 ≤ ip v v := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro r hr; have := hr.1; rw [mul_assoc]; exact mul_nonneg this (mul_self_nonneg _)

open Set Filter Topology MeasureTheory in
lemma ftc {N v w : ℝ → ℝ} (c l : ℝ) (hv : Cl v) (hw : Cl w) (hN : ∀ r, 0 < r → HasDerivAt N (c * (r * v r * w r)) r)
    (h0 : Tendsto N (𝓝[>] 0) (𝓝 l)) : c * ip v w = N 1 - l := by
  unfold ip
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one (fun x hx => hN x hx.1)
    ((ig_int hv hw 1 zero_le_one).const_mul c) h0 ((hN 1 one_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

open Set Filter Topology in
lemma ip_ph_orth (c d : ℝ) (hc : ph c 1 = 0) (hd : ph d 1 = 0) (hcd : c ≠ d) : ip (ph c) (ph d) = 0 := by
  have := ftc (N := fun r => ph d r * pg c r - ph c r * pg d r) (d - c) 0 (ph_cl c) (ph_cl d) (by
    intro r hr
    refine ((((ph_sol d).1 r hr).mul ((ph_sol c).2 r hr)).sub (((ph_sol c).1 r hr).mul ((ph_sol d).2 r hr))).congr_deriv ?_
    field_simp; ring) (by simpa using (lim_mul_sq (ph_cl d).2 (pg_good c)).sub (lim_mul_sq (ph_cl c).2 (pg_good d)))
  simp only [hc, hd] at this
  have h : d - c ≠ 0 := sub_ne_zero.2 hcd.symm
  simpa [h] using this

open Set Filter Topology in
lemma ip_ph_self (c : ℝ) (hc : ph c 1 = 0) (hc0 : c ≠ 0) : ip (ph c) (ph c) = 2 * c * (f1 c)^2 := by
  have hpg0 : Tendsto (pg c) (𝓝[>] 0) (𝓝 0) := by
    have := ((pg_cont c).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa [pg] using this
  have := ftc (N := fun r => pg c r ^ 2 + c * r^2 * ph c r^2) (2*c) 0 (ph_cl c) (ph_cl c) (by
    intro r hr
    refine ((((ph_sol c).2 r hr).pow 2).add (((hasDerivAt_pow 2 r).const_mul c).mul (((ph_sol c).1 r hr).pow 2))).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast; field_simp; ring) (by
      have h1 : Continuous (fun r => pg c r ^ 2 + c * r^2 * ph c r^2) := by
        have := pg_cont c; have := ph_cont c; fun_prop
      have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa [pg] using this)
  have h2 : pg c 1 = 2 * c * f1 c := by simp [pg]
  rw [hc, h2] at this
  have h3 : 2 * c ≠ 0 := by simpa using hc0
  apply mul_left_cancel₀ h3
  rw [this]; ring


noncomputable def gF (x r : ℝ) : ℝ := ∫ q in r..1, 1 / (q * ph (-x) q ^ 2)
noncomputable def Fx (x r : ℝ) : ℝ := ph (-x) r * gF x r
noncomputable def px (x r : ℝ) : ℝ := pg (-x) r * gF x r - 1 / ph (-x) r

lemma ph_neg_ge {x : ℝ} (hx : 0 < x) (r : ℝ) : 1 ≤ ph (-x) r := by
  unfold ph
  have := f0_neg_lb (x := x * r^2) (by positivity)
  rw [show -x * r^2 = -(x * r^2) by ring]
  have : 0 ≤ x * r^2 := by positivity
  linarith

open Set Filter Topology MeasureTheory in
lemma gF_cont {x : ℝ} (hx : 0 < x) : ContinuousOn (fun q => 1 / (q * ph (-x) q ^ 2)) (Ioi 0) := by
  intro q hq
  have h1 := ph_neg_ge hx q
  have hq' : 0 < q := hq
  have := ph_cont (-x)
  exact (continuousAt_const.div (by fun_prop) (by positivity)).continuousWithinAt

open Set Filter Topology MeasureTheory in
lemma gF_deriv {x : ℝ} (hx : 0 < x) (r : ℝ) (hr : 0 < r) : HasDerivAt (gF x) (-(1 / (r * ph (-x) r ^ 2))) r := by
  have hc := gF_cont hx
  apply intervalIntegral.integral_hasDerivAt_left
  · apply ContinuousOn.intervalIntegrable
    apply hc.mono
    intro u hu
    rw [mem_uIcc] at hu
    have : (0:ℝ) < u := by rcases hu with h | h <;> linarith [h.1]
    exact this
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioi r hr
  · exact (hc r hr).continuousAt (Ioi_mem_nhds hr)

lemma Fx_sol {x : ℝ} (hx : 0 < x) : Sol (Fx x) (px x) (fun r => -x * Fx x r) := by
  constructor
  · intro r hr
    have h1 := ph_neg_ge hx r
    have h2 : ph (-x) r ≠ 0 := by positivity
    refine (((ph_sol (-x)).1 r hr).mul (gF_deriv hx r hr)).congr_deriv ?_
    unfold px; field_simp; ring
  · intro r hr
    have h1 := ph_neg_ge hx r
    have h2 : ph (-x) r ≠ 0 := by positivity
    have h3 := (((ph_sol (-x)).1 r hr).inv h2)
    have h4 := (((ph_sol (-x)).2 r hr).mul (gF_deriv hx r hr)).sub h3
    refine (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => ?_))).congr_deriv ?_
    · simp [px]
    · unfold Fx; field_simp; ring

open Set Filter Topology MeasureTheory in
lemma gF_bd {x : ℝ} (hx : 0 < x) (r : ℝ) (hr : 0 < r) (h1 : r ≤ 1) : |gF x r| ≤ 4 / Real.sqrt (Real.sqrt r) := by
  have hs := ss_pos hr
  have hi : ∀ q, r ≤ q → 0 < q := fun q hq => hr.trans_le hq
  have a1 : 0 ≤ gF x r := by
    apply intervalIntegral.integral_nonneg h1
    intro q hq; have := hi q hq.1; have := ph_neg_ge hx q; positivity
  have a2 : gF x r ≤ ∫ q in r..1, 1/q := by
    apply intervalIntegral.integral_mono_on h1
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h1]
      exact (gF_cont hx).mono (fun q hq => hi q hq.1)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h1]
      intro q hq
      have := (hi q hq.1).ne'
      exact (continuousAt_const.div continuousAt_id this).continuousWithinAt
    · intro q hq
      have h2 := hi q hq.1; have h3 := ph_neg_ge hx q
      apply one_div_le_one_div_of_le h2
      nlinarith [mul_le_mul h3 h3 zero_le_one (by linarith)]
  rw [integral_one_div_of_pos hr one_pos] at a2
  rw [abs_of_nonneg a1]
  refine a2.trans ?_
  have h4 : Real.log (Real.sqrt (Real.sqrt r)) = Real.log r / 4 := by
    rw [Real.log_sqrt (Real.sqrt_nonneg r), Real.log_sqrt hr.le]; ring
  have h5 := Real.one_sub_inv_le_log_of_pos hs
  rw [Real.log_div one_ne_zero hr.ne', Real.log_one, div_eq_mul_inv]
  linarith

lemma Fx_cl {x : ℝ} (hx : 0 < x) : Cl (Fx x) := by
  refine ⟨(Fx_sol hx).cont, ?_⟩
  obtain ⟨C, h0, hC⟩ := bdd01 _ (ph_cont (-x))
  refine ⟨C * 4, by positivity, fun r hr h1 => ?_⟩
  unfold Fx
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul (hC r hr.le h1) (gF_bd hx r hr h1) (abs_nonneg _) h0

open Set in
lemma px_good {x : ℝ} (hx : 0 < x) : GoodP (fun r => px x r + 1) := by
  obtain ⟨C, h0, hC⟩ := pg_bd (-x)
  refine ⟨C * 4 + C, by positivity, fun r hr h1 => ?_⟩
  have hs := ss_pos hr
  have hs1 := ss_le h1
  have h2 := ph_neg_ge hx r
  have e : px x r + 1 = pg (-x) r * gF x r + (ph (-x) r - 1) / ph (-x) r := by unfold px; field_simp; ring
  have b1 : |pg (-x) r * gF x r| ≤ C * 4 * Real.sqrt r := by
    rw [abs_mul]
    calc _ ≤ C * r^2 * (4 / Real.sqrt (Real.sqrt r)) := mul_le_mul (hC r hr.le h1) (gF_bd hx r hr h1) (abs_nonneg _) (by positivity)
      _ = C * 4 * Real.sqrt (Real.sqrt r)^7 := by nth_rw 1 [ss4 hr]; field_simp
      _ ≤ C * 4 * Real.sqrt (Real.sqrt r)^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one hs.le hs1 (by norm_num)
      _ = _ := by rw [← ss2 hr]
  have b2 : |(ph (-x) r - 1) / ph (-x) r| ≤ C * Real.sqrt r := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    have b3 : ph (-x) r - 1 ≤ C * r := by
      obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (ph (-x)) (fun q => pg (-x) q / q) hr (ph_cont _).continuousOn (fun q hq => (ph_sol (-x)).1 q hq.1)
      have e0 : ph (-x) 0 = 1 := by simp [ph, f0_zero]
      rw [e0, sub_zero] at hc2
      have h5 := (le_abs_self _).trans (hC c hc1.1.le (hc1.2.le.trans h1))
      have h6 : pg (-x) c / c ≤ C * c := by rw [div_le_iff₀ hc1.1]; linarith
      rw [hc2, div_le_iff₀ hr] at h6
      have h7 : c ≤ 1 := hc1.2.le.trans h1
      have h8 : C * c * r ≤ C * 1 * r := by gcongr
      linarith
    have b4 : r ≤ Real.sqrt r := by
      have := Real.sq_sqrt hr.le; have := Real.sqrt_nonneg r; have : Real.sqrt r ≤ 1 := Real.sqrt_le_one.2 h1
      nlinarith
    calc _ ≤ ph (-x) r - 1 := div_le_self (by linarith) h2
      _ ≤ C * r := b3
      _ ≤ _ := by gcongr
  show |px x r + 1| ≤ _
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

lemma Fx_one (x : ℝ) : Fx x 1 = 0 := by simp [Fx, gF]
lemma px_one (x : ℝ) : px x 1 = - (1 / f0 (-x)) := by simp [px, gF, ph]

open Filter Topology in
lemma ip_F_ph {x : ℝ} (hx : 0 < x) (c : ℝ) (hc : ph c 1 = 0) (hc0 : 0 < c) : ip (Fx x) (ph c) = 1 / (c + x) := by
  have t1 : Tendsto (ph c) (𝓝[>] 0) (𝓝 1) := by
    have := ((ph_cont c).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); simpa [ph, f0_zero] using this
  have t := ((lim_mul_sq (ph_cl c).2 (px_good hx)).sub t1).sub (lim_mul_sq (Fx_cl hx).2 (pg_good c))
  have := ftc (N := fun r => ph c r * px x r - Fx x r * pg c r) (c + x) (0 - 1 - 0) (Fx_cl hx) (ph_cl c) (by
    intro r hr
    refine ((((ph_sol c).1 r hr).mul ((Fx_sol hx).2 r hr)).sub (((Fx_sol hx).1 r hr).mul ((ph_sol c).2 r hr))).congr_deriv ?_
    field_simp; ring) (t.congr (fun r => by ring))
  simp only [hc, Fx_one] at this
  have h : c + x ≠ 0 := by positivity
  rw [eq_div_iff h]; linarith

open Filter Topology in
lemma ip_F_self {x : ℝ} (hx : 0 < x) : ip (Fx x) (Fx x) = (1 - 1 / f0 (-x)^2) / (2 * x) := by
  have t1 : Tendsto (fun r => px x r + 1) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Good (fun _ => (1:ℝ)) := good_of_cont _ continuous_const
    simpa using lim_mul_sq h1 (px_good hx)
  have t2 := lim_mul_sq (Fx_cl hx).2 (good_r (Fx_cl hx).2)
  have t0 : Tendsto (fun r:ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t := ((t1.sub_const 1).pow 2).sub ((t0.mul t2).const_mul x)
  have := ftc (N := fun r => px x r ^2 - x * r^2 * Fx x r^2) (-2*x) ((0-1)^2 - x * (0 * 0)) (Fx_cl hx) (Fx_cl hx) (by
    intro r hr
    refine ((((Fx_sol hx).2 r hr).pow 2).sub (((hasDerivAt_pow 2 r).const_mul x).mul (((Fx_sol hx).1 r hr).pow 2))).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast; field_simp; ring) (t.congr (fun r => by ring))
  simp only [Fx_one, px_one] at this
  have h1 : f0 (-x) ≠ 0 := by have := f0_neg_lb hx.le; exact (by linarith : 0 < f0 (-x)).ne'
  field_simp at this ⊢
  linarith

open Set Filter Topology MeasureTheory in
lemma prim_deriv {v w : ℝ → ℝ} (hv : Cl v) (hw : Cl w) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun u => ∫ q in (0:ℝ)..u, q * v q * w q) (r * v r * w r) r := by
  have hc := (ig_cont hv hw).mono Ioi_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right (ig_int hv hw r hr.le) (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    ((hc r hr).continuousAt (Ioi_mem_nhds hr))
open Set Filter Topology MeasureTheory in
lemma prim_lim {v w : ℝ → ℝ} (hv : Cl v) (hw : Cl w) :
    Tendsto (fun u => ∫ q in (0:ℝ)..u, q * v q * w q) (𝓝[>] 0) (𝓝 0) := by
  have h := intervalIntegral.continuousOn_primitive_interval (f := fun q => q * v q * w q) (a := 0) (b := 1) (μ := volume)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 (ig_int hv hw 1 zero_le_one)).mono_set (by rw [uIcc_of_le zero_le_one]))
  have h2 := h 0 (by simp)
  rw [ContinuousWithinAt, intervalIntegral.integral_same, uIcc_of_le zero_le_one] at h2
  apply h2.mono_left
  rw [← nhdsWithin_Ioo_eq_nhdsGT (show (0:ℝ) < 1 by norm_num)]
  exact nhdsWithin_mono _ Ioo_subset_Icc_self

open Set Filter Topology MeasureTheory in
lemma PIC {v p w : ℝ → ℝ} (h : Sol v p w) (hv : Cl v) (hw : Cl w) (hp : GoodP p) (l : ℝ) (v1 : v 1 = 0)
    (hz : ∀ r, 0 < r → r ≤ 1 → ph l r = 0 → v r = 0 ∧ pg l r ≠ 0) : 0 ≤ ip v w - l * ip v v := by
  set A : ℝ → ℝ := fun r => v r * p r + ((∫ q in (0:ℝ)..r, q * v q * w q) - l * ∫ q in (0:ℝ)..r, q * v q * v q) - v r^2 * pg l r / ph l r with hA
  have dA : ∀ r, 0 < r → r ≤ 1 → ∃ a, 0 ≤ a ∧ HasDerivAt A a r := by
    intro r hr hr1
    have d1 := (h.1 r hr).mul (h.2 r hr)
    have d2 := (prim_deriv hv hw r hr).sub ((prim_deriv hv hv r hr).const_mul l)
    by_cases h0 : ph l r = 0
    · obtain ⟨vr, gr⟩ := hz r hr hr1 h0
      have d3 : HasDerivAt (fun r => v r^2 * pg l r / ph l r) (p r^2/r) r := by
        rw [hasDerivAt_iff_tendsto_slope]
        have s1 := (hasDerivAt_iff_tendsto_slope.1 (h.1 r hr))
        have s2 := (hasDerivAt_iff_tendsto_slope.1 ((ph_sol l).1 r hr))
        have s3 : Tendsto (pg l) (𝓝[≠] r) (𝓝 (pg l r)) := ((pg_cont l).tendsto r).mono_left nhdsWithin_le_nhds
        have s4 := (s3.mul (s1.pow 2)).div s2 (div_ne_zero gr hr.ne')
        have e : pg l r * (p r / r)^2 / (pg l r / r) = p r^2/r := by field_simp
        rw [e] at s4
        refine s4.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z - r ≠ 0 := sub_ne_zero.2 hz
        simp only [slope_def_field, vr, h0, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
        by_cases hq : ph l z = 0
        · simp [hq]
        · field_simp; ring
      refine ⟨0, le_refl _, ((d1.add d2).sub d3).congr_deriv ?_⟩
      rw [vr]; ring
    · have d3 := (((h.1 r hr).pow 2).mul ((ph_sol l).2 r hr)).div ((ph_sol l).1 r hr) h0
      refine ⟨(p r - v r * pg l r / ph l r)^2 / r, by positivity, ((d1.add d2).sub d3).congr_deriv ?_⟩
      simp only [Pi.pow_apply, Pi.mul_apply]
      push_cast; field_simp; ring
  have mono : MonotoneOn A (Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · intro r hr; obtain ⟨a, _, ha⟩ := dA r hr.1 hr.2; exact ha.continuousAt.continuousWithinAt
    · intro r hr; rw [interior_Ioc] at hr
      obtain ⟨a, _, ha⟩ := dA r hr.1 hr.2.le; exact ha.differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Ioc] at hr
      obtain ⟨a, h0, ha⟩ := dA r hr.1 hr.2.le; rw [ha.deriv]; exact h0
  have A1 : A 1 = ip v w - l * ip v v := by simp [hA, v1, ip]
  have lim : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have t1 : Tendsto (ph l) (𝓝[>] 0) (𝓝 1) := by
      have := ((ph_cont l).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)); simpa [ph, f0_zero] using this
    have gv : GoodP (fun r => v r * pg l r) := by
      obtain ⟨C, hC, a⟩ := hv.2; obtain ⟨D, hD, b⟩ := pg_bd l
      refine ⟨C * D, by positivity, fun r h0 h1 => ?_⟩
      have s := ss_pos h0
      rw [abs_mul]
      calc _ ≤ C / Real.sqrt (Real.sqrt r) * (D * r^2) := mul_le_mul (a r h0 h1) (b r h0.le h1) (abs_nonneg _) (by positivity)
        _ = C * D * Real.sqrt (Real.sqrt r)^7 := by nth_rw 2 [ss4 h0]; field_simp
        _ ≤ C * D * Real.sqrt (Real.sqrt r)^2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one s.le (ss_le h1) (by norm_num)
        _ = _ := by rw [← ss2 h0]
    have t := ((lim_mul_sq hv.2 hp).add ((prim_lim hv hw).sub ((prim_lim hv hv).const_mul l))).sub ((lim_mul_sq hv.2 gv).div t1 one_ne_zero)
    have e0 : (0:ℝ) + (0 - l * 0) - 0 / 1 = 0 := by ring
    rw [e0] at t
    refine t.congr (fun r => ?_)
    simp only [hA, Pi.div_apply]; ring
  rw [← A1]
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
  exact mono ⟨hr.1, hr.2.le⟩ ⟨one_pos, le_refl _⟩ hr.2.le

lemma ph_one (c : ℝ) : ph c 1 = f0 c := by simp [ph]

lemma sumip (l : ℕ → ℝ) (hm : StrictMono l) (h0 : ∀ k, 0 < l k) (hz : ∀ k, f0 (l k) = 0) (d : ℕ → ℝ) (n j : ℕ) (hj : j < n) :
    ip (fun r => ∑ i ∈ Finset.range n, d i * ph (l i) r) (ph (l j)) = d j * (2 * l j * f1 (l j)^2) := by
  rw [ip_sum (v := fun i r => d i * ph (l i) r) (fun i => (ph_cl _).smul _) (ph_cl _)]
  rw [Finset.sum_eq_single j]
  · rw [ip_smul, ip_ph_self _ (by rw [ph_one]; exact hz j) (h0 j).ne']
  · intro i _ hij
    rw [ip_smul, ip_ph_orth _ _ (by rw [ph_one]; exact hz i) (by rw [ph_one]; exact hz j) (hm.injective.ne hij), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

lemma qform (l : ℕ → ℝ) (hm : StrictMono l) (h0 : ∀ k, 0 < l k) (hz : ∀ k, f0 (l k) = 0) (h1 : ∀ k, f1 (l k) ≠ 0)
    (hen : ∀ y, 0 < y → f0 y = 0 → ∃ k, l k = y) {u pu wu : ℝ → ℝ} (hu : Sol u pu wu) (cu : Cl u) (cw : Cl wu) (gp : GoodP pu)
    (u1 : u 1 = 0) (hb : ∀ j, ip wu (ph (l j)) = l j * ip u (ph (l j))) (α : ℝ) (c : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i, i < n → α * u (Real.sqrt (l i / l n)) + ∑ j ∈ Finset.range n, c j * ph (l j) (Real.sqrt (l i / l n)) = 0) :
    0 ≤ α^2 * (ip u wu - l n * ip u u) + 2 * α * (∑ j ∈ Finset.range n, c j * (l j - l n) * ip u (ph (l j)))
      + ∑ j ∈ Finset.range n, c j ^2 * (l j - l n) * (2 * l j * f1 (l j)^2) := by
  have Cs : ∀ d : ℕ → ℝ, Cl (fun r => ∑ j ∈ Finset.range n, d j * ph (l j) r) := fun d =>
    Cl.sum (v := fun j r => d j * ph (l j) r) (fun j => (ph_cl _).smul _) n
  have S1 := (hu.smul α).add (Sol.sum (fun j => (ph_sol (l j)).smul (c j)) n)
  have G1 := (gp.smul α).add (GoodP.sum (fun j => (pg_good (l j)).smul (c j)) n)
  have ew : (fun r => α * wu r + ∑ i ∈ Finset.range n, c i * (l i * ph (l i) r)) = fun r => α * wu r + ∑ i ∈ Finset.range n, (c i * l i) * ph (l i) r := by
    ext r; congr 1; apply Finset.sum_congr rfl; intro i _; ring
  rw [ew] at S1
  have cv := (cu.smul α).add (Cs c)
  have cww := (cw.smul α).add (Cs (fun i => c i * l i))
  have key := PIC S1 cv cww G1 (l n) (by
      simp only [u1, ph_one, hz]; simp) (by
      intro r hr hr1 h
      have hp : 0 < l n * r^2 := by have := h0 n; positivity
      obtain ⟨i, hi⟩ := hen _ hp h
      have hle : l i ≤ l n := by
        have h5 := h0 n
        have h6 : r^2 ≤ 1 := by nlinarith
        rw [hi]; nlinarith
      have hin : i ≤ n := hm.le_iff_le.1 hle
      constructor
      · rcases hin.lt_or_eq with h2 | h2
        · have := hc i h2
          have e : Real.sqrt (l i / l n) = r := by
            rw [hi, mul_div_cancel_left₀ _ (h0 n).ne', Real.sqrt_sq hr.le]
          rw [e] at this; exact this
        · rw [h2] at hi
          have h3 : r^2 = 1 := by
            have := h0 n
            apply mul_left_cancel₀ this.ne'; linarith
          have h4 : r = 1 := by nlinarith
          rw [h4]; simp only [u1, ph_one, hz]; simp
      · unfold pg; rw [← hi]
        have := h0 n; have := h1 i
        positivity)
  have es : ∀ X, Cl X → ip (fun r => ∑ i ∈ Finset.range n, c i * ph (l i) r) X = ∑ i ∈ Finset.range n, c i * ip X (ph (l i)) := by
    intro X hX
    rw [ip_sum (v := fun i r => c i * ph (l i) r) (fun i => (ph_cl _).smul _) hX]
    apply Finset.sum_congr rfl; intro i _; rw [ip_smul, ip_comm]
  have es2 : ip u (fun r => ∑ i ∈ Finset.range n, (c i * l i) * ph (l i) r) = ∑ i ∈ Finset.range n, (c i * l i) * ip u (ph (l i)) := by
    rw [ip_comm, ip_sum (v := fun i r => (c i * l i) * ph (l i) r) (fun i => (ph_cl _).smul _) cu]
    apply Finset.sum_congr rfl; intro i _; rw [ip_smul, ip_comm]
  have e1 : ip (fun r => α * u r + ∑ i ∈ Finset.range n, c i * ph (l i) r) (fun r => α * wu r + ∑ i ∈ Finset.range n, (c i * l i) * ph (l i) r)
     = α^2 * ip u wu + α * (∑ i ∈ Finset.range n, (c i * l i) * ip u (ph (l i))) + α * (∑ i ∈ Finset.range n, c i * (l i * ip u (ph (l i)))) + ∑ i ∈ Finset.range n, c i * ((c i * l i) * (2 * l i * f1 (l i)^2)) := by
    rw [ip_add (cu.smul α) (Cs c) cww, ip_smul, ip_comm u, ip_add (cw.smul α) (Cs _) cu, ip_smul, ip_comm wu, ip_comm _ u, es2, es _ cww]
    have : ∀ i ∈ Finset.range n, c i * ip (fun r => α * wu r + ∑ i ∈ Finset.range n, (c i * l i) * ph (l i) r) (ph (l i)) = α * (c i * (l i * ip u (ph (l i)))) + c i * ((c i * l i) * (2 * l i * f1 (l i)^2)) := by
      intro i hi
      rw [ip_add (cw.smul α) (Cs _) (ph_cl _), ip_smul, hb, sumip l hm h0 hz (fun i => c i * l i) n i (Finset.mem_range.1 hi)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have e2 : ip (fun r => α * u r + ∑ i ∈ Finset.range n, c i * ph (l i) r) (fun r => α * u r + ∑ i ∈ Finset.range n, c i * ph (l i) r)
     = α^2 * ip u u + 2 * α * (∑ i ∈ Finset.range n, c i * ip u (ph (l i))) + ∑ i ∈ Finset.range n, c i * (c i * (2 * l i * f1 (l i)^2)) := by
    rw [ip_add (cu.smul α) (Cs c) cv, ip_smul, ip_comm u, ip_add (cu.smul α) (Cs _) cu, ip_smul, es _ cu, es _ cv]
    have : ∀ i ∈ Finset.range n, c i * ip (fun r => α * u r + ∑ i ∈ Finset.range n, c i * ph (l i) r) (ph (l i)) = α * (c i * (ip u (ph (l i)))) + c i * (c i * (2 * l i * f1 (l i)^2)) := by
      intro i hi
      rw [ip_add (cu.smul α) (Cs _) (ph_cl _), ip_smul, sumip l hm h0 hz c n i (Finset.mem_range.1 hi)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [e1, e2] at key
  refine key.trans (le_of_eq ?_)
  have q1 : ∑ j ∈ Finset.range n, c j * (l j - l n) * ip u (ph (l j)) = (∑ i ∈ Finset.range n, (c i * l i) * ip u (ph (l i))) - l n * ∑ i ∈ Finset.range n, c i * ip u (ph (l i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  have q2 : ∑ i ∈ Finset.range n, c i * (l i * ip u (ph (l i))) = ∑ i ∈ Finset.range n, (c i * l i) * ip u (ph (l i)) := by
    apply Finset.sum_congr rfl; intro i _; ring
  have q3 : ∑ j ∈ Finset.range n, c j ^2 * (l j - l n) * (2 * l j * f1 (l j)^2) = ∑ i ∈ Finset.range n, c i * ((c i * l i) * (2 * l i * f1 (l i)^2)) - l n * ∑ i ∈ Finset.range n, c i * (c i * (2 * l i * f1 (l i)^2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [q1, q2, q3]; ring

lemma solve_c (l : ℕ → ℝ) (hm : StrictMono l) (h0 : ∀ k, 0 < l k) (hz : ∀ k, f0 (l k) = 0) (h1 : ∀ k, f1 (l k) ≠ 0)
    (hen : ∀ y, 0 < y → f0 y = 0 → ∃ k, l k = y) (n : ℕ) (t : ℕ → ℝ) :
    ∃ c : ℕ → ℝ, ∀ i, i < n → ∑ j ∈ Finset.range n, c j * ph (l j) (Real.sqrt (l i / l n)) = t i := by
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c i => ∑ j : Fin n, c j * ph (l j) (Real.sqrt (l i / l n))
      map_add' := by intro a b; ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a b; ext i; simp [Finset.mul_sum, mul_assoc] }
  let ex : (Fin n → ℝ) → ℕ → ℝ := fun c k => if h : k < n then c ⟨k, h⟩ else 0
  have hex : ∀ c : Fin n → ℝ, ∀ i : Fin n, ∑ j ∈ Finset.range n, ex c j * ph (l j) (Real.sqrt (l i / l n)) = T c i := by
    intro c i
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl; intro j _; simp [ex]
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have Cz : Cl (fun _ => (0:ℝ)) := ⟨fun r _ => continuousAt_const, 0, le_refl _, fun r _ _ => by simp⟩
    have Gz : GoodP (fun _ => (0:ℝ)) := ⟨0, le_refl _, fun r _ _ => by simp⟩
    have q := qform l hm h0 hz h1 hen Sol.zero Cz Cz Gz rfl (by intro j; simp [ip]) 0 (ex c) n (by
      intro i hi
      have := hex c ⟨i, hi⟩
      rw [hc] at this
      simpa using this)
    have nonpos : ∀ j ∈ Finset.range n, ex c j ^2 * (l j - l n) * (2 * l j * f1 (l j)^2) ≤ 0 := by
      intro j hj
      have a := hm (Finset.mem_range.1 hj)
      have b := h0 j
      have : 0 ≤ ex c j^2 * (l n - l j) * (2 * l j * f1 (l j)^2) := by
        have : 0 ≤ l n - l j := by linarith
        positivity
      linarith
    have z : ∑ j ∈ Finset.range n, ex c j ^2 * (l j - l n) * (2 * l j * f1 (l j)^2) = 0 := by
      apply le_antisymm (Finset.sum_nonpos nonpos)
      simpa using q
    rw [Finset.sum_eq_zero_iff_of_nonpos nonpos] at z
    ext j
    have h := z j (Finset.mem_range.2 j.2)
    have a := hm j.2
    have b := h0 j
    have c1 := h1 j
    have e : ex c j = c j := by simp [ex]
    rw [e] at h
    have h2 : l j - l n ≠ 0 := by linarith
    have h3 : 2 * l j * f1 (l j)^2 ≠ 0 := by positivity
    have h4 : c j ^2 = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h h2
      · exact absurd h h3
    simpa using h4
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.1 inj) (fun i => t i)
  refine ⟨ex c, fun i hi => ?_⟩
  have := hex c ⟨i, hi⟩
  rw [hc] at this; exact this

lemma complete (l : ℕ → ℝ) (hm : StrictMono l) (h0 : ∀ k, 0 < l k) (hz : ∀ k, f0 (l k) = 0) (h1 : ∀ k, f1 (l k) ≠ 0)
    (hen : ∀ y, 0 < y → f0 y = 0 → ∃ k, l k = y) {u pu wu : ℝ → ℝ} (hu : Sol u pu wu) (cu : Cl u) (cw : Cl wu) (gp : GoodP pu)
    (u1 : u 1 = 0) (hb : ∀ j, ip wu (ph (l j)) = l j * ip u (ph (l j))) (n : ℕ) :
    l n * (ip u u - ∑ j ∈ Finset.range n, ip u (ph (l j))^2 / (2 * l j * f1 (l j)^2)) ≤ ip u wu := by
  obtain ⟨c, hc⟩ := solve_c l hm h0 hz h1 hen n (fun i => - u (Real.sqrt (l i / l n)))
  have q := qform l hm h0 hz h1 hen hu cu cw gp u1 hb 1 c n (fun i hi => by rw [hc i hi]; ring)
  have k : (∑ j ∈ Finset.range n, 2 * (c j * (l j - l n) * ip u (ph (l j)))) + ∑ j ∈ Finset.range n, c j ^2 * (l j - l n) * (2 * l j * f1 (l j)^2)
     ≤ ∑ j ∈ Finset.range n, l n * (ip u (ph (l j))^2 / (2 * l j * f1 (l j)^2)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have a := hm (Finset.mem_range.1 hj)
    have b := h0 j
    have c1 := h1 j
    set e := 2 * l j * f1 (l j)^2 with he
    have ep : 0 < e := by positivity
    set B := ip u (ph (l j))
    have s : 2 * (c j * (l j - l n) * B) + c j^2 * (l j - l n) * e = (l j - l n) * (e * (c j + B/e)^2) + (l n - l j) * (B^2/e) := by field_simp; ring
    rw [s]
    have s1 : 0 ≤ (l n - l j) * (e * (c j + B/e)^2) := mul_nonneg (by linarith) (by positivity)
    have s2 : 0 ≤ l j * (B^2/e) := by positivity
    linarith
  rw [← Finset.mul_sum] at k
  rw [← Finset.mul_sum] at k
  linarith

open Filter Topology in
lemma R_id (l : ℕ → ℝ) (hm : StrictMono l) (h0 : ∀ k, 0 < l k) (hz : ∀ k, f0 (l k) = 0) (h1 : ∀ k, f1 (l k) ≠ 0)
    (hen : ∀ y, 0 < y → f0 y = 0 → ∃ k, l k = y) (hlt : Tendsto l atTop atTop) (x : ℝ) (hx : 0 < x) :
    HasSum (fun k => (1 / (4 * l k * f1 (l k)^2)) / (l k + x)^2) ((1 - 1 / f0 (-x)^2) / (4 * x)) := by
  set e : ℕ → ℝ := fun k => 2 * l k * f1 (l k)^2 with he
  have ep : ∀ k, 0 < e k := by intro k; have := h0 k; have := h1 k; simp only [he]; positivity
  have hF := ip_F_self hx
  have hFb : ∀ {y : ℝ}, 0 < y → ∀ j, ip (Fx y) (ph (l j)) = 1 / (l j + y) := fun hy j => ip_F_ph hy _ (by rw [ph_one]; exact hz j) (h0 j)
  set X := ip (Fx x) (Fx x) with hX
  set s : ℕ → ℝ := fun k => (1 / (l k + x))^2 / e k with hs
  have snn : ∀ k, 0 ≤ s k := by intro k; have := ep k; simp only [hs]; positivity
  have bes : ∀ n, ∑ k ∈ Finset.range n, s k ≤ X := by
    intro n
    have Cs : Cl (fun r => ∑ j ∈ Finset.range n, (-(1/(l j + x))/e j) * ph (l j) r) :=
      Cl.sum (v := fun j r => (-(1/(l j + x))/e j) * ph (l j) r) (fun j => (ph_cl _).smul _) n
    have cF := Fx_cl hx
    have cv := cF.add Cs
    have q := ip_self_nonneg (fun r => Fx x r + ∑ j ∈ Finset.range n, (-(1/(l j + x))/e j) * ph (l j) r)
    rw [ip_add cF Cs cv, ip_comm (Fx x), ip_add cF Cs cF, ip_sum (v := fun j r => (-(1/(l j + x))/e j) * ph (l j) r) (fun j => (ph_cl _).smul _) cF,
      ip_sum (v := fun j r => (-(1/(l j + x))/e j) * ph (l j) r) (fun j => (ph_cl _).smul _) cv] at q
    have a1 : ∀ j ∈ Finset.range n, ip (fun r => (-(1/(l j + x))/e j) * ph (l j) r) (Fx x) = - s j := by
      intro j _; rw [ip_smul, ip_comm, hFb hx]; simp only [hs]; ring
    have a2 : ∀ j ∈ Finset.range n, ip (fun r => (-(1/(l j + x))/e j) * ph (l j) r) (fun r => Fx x r + ∑ j ∈ Finset.range n, (-(1/(l j + x))/e j) * ph (l j) r) = 0 := by
      intro j hj
      rw [ip_smul, ip_comm, ip_add cF Cs (ph_cl _), hFb hx, sumip l hm h0 hz (fun j => -(1/(l j + x))/e j) n j (Finset.mem_range.1 hj)]
      have := (ep j).ne'
      show _ * (_ + _ * e j) = 0
      field_simp; ring
    rw [Finset.sum_congr rfl a1, Finset.sum_congr rfl a2, Finset.sum_neg_distrib, Finset.sum_const_zero] at q
    linarith
  have ssum : Summable s := summable_of_sum_range_le snn bes
  have up : ∑' k, s k ≤ X := Real.tsum_le_of_sum_range_le snn bes
  have low1 : ∀ t, x ≤ t → ip (fun r => Fx x r - Fx t r) (fun r => Fx x r - Fx t r) ≤ ∑' k, s k := by
    intro t hxt
    have ht : 0 < t := hx.trans_le hxt
    set u := fun r => Fx x r - Fx t r with hu
    have eu : u = fun r => Fx x r + (-1) * Fx t r := by ext r; simp only [hu]; ring
    have cu : Cl u := by rw [eu]; exact (Fx_cl hx).add ((Fx_cl ht).smul (-1))
    have cw : Cl (fun r => -x * Fx x r - -t * Fx t r) := by
      have := ((Fx_cl hx).smul (-x)).add ((Fx_cl ht).smul t)
      convert this using 2; ring
    have gp : GoodP (fun r => px x r - px t r) := by
      have := (px_good hx).add ((px_good ht).smul (-1))
      convert this using 2; ring
    have bu : ∀ j, ip u (ph (l j)) = 1/(l j + x) - 1/(l j + t) := by
      intro j; rw [eu, ip_add (Fx_cl hx) ((Fx_cl ht).smul (-1)) (ph_cl _), ip_smul, hFb hx, hFb ht]; ring
    have bw : ∀ j, ip (fun r => -x * Fx x r - -t * Fx t r) (ph (l j)) = l j * ip u (ph (l j)) := by
      intro j
      have e1 : (fun r => -x * Fx x r - -t * Fx t r) = fun r => -x * Fx x r + t * Fx t r := by ext r; ring
      rw [e1, ip_add ((Fx_cl hx).smul _) ((Fx_cl ht).smul _) (ph_cl _), ip_smul, ip_smul, hFb hx, hFb ht, bu]
      have := h0 j
      field_simp; ring
    have comp := complete l hm h0 hz h1 hen ((Fx_sol hx).sub (Fx_sol ht)) cu cw gp (by simp [Fx_one]) bw
    set Kc := ip u (fun r => -x * Fx x r - -t * Fx t r)
    have b1 : ∀ n, ip u u ≤ ∑' k, s k + Kc / l n := by
      intro n
      have c1 := comp n
      have c2 : ∑ j ∈ Finset.range n, ip u (ph (l j))^2 / (2 * l j * f1 (l j)^2) ≤ ∑' k, s k := by
        refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (ssum.sum_le_tsum (Finset.range n) (fun k _ => snn k))
        rw [bu]
        have a1 := h0 j
        have a2 := ep j
        have a3 : 1/(l j + t) ≤ 1/(l j + x) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have a4 : 0 < 1/(l j + t) := by positivity
        show _ / e j ≤ _ / e j
        gcongr
        all_goals linarith
      have c3 := h0 n
      have c4 : ip u u - ∑ j ∈ Finset.range n, ip u (ph (l j))^2 / (2 * l j * f1 (l j)^2) ≤ Kc / l n := by
        rw [le_div_iff₀ c3]; linarith
      linarith
    have b2 : Tendsto (fun n => ∑' k, s k + Kc / l n) atTop (𝓝 (∑' k, s k + 0)) := (tendsto_const_nhds.div_atTop hlt).const_add _
    rw [add_zero] at b2
    exact ge_of_tendsto' b2 b1
  have low2 : ∀ d, 0 < d → x ≤ 1/d^2 → X * (1 - d) - d/2 ≤ ∑' k, s k := by
    intro d hd hxd
    set t := 1/d^2 with ht
    have tp : 0 < t := by positivity
    have q := low1 t hxd
    have cx := Fx_cl hx
    have ct := Fx_cl tp
    have eu : (fun r => Fx x r - Fx t r) = fun r => Fx x r + (-1) * Fx t r := by ext r; ring
    have cu : Cl (fun r => Fx x r + (-1) * Fx t r) := cx.add (ct.smul (-1))
    have e1 : ip (fun r => Fx x r - Fx t r) (fun r => Fx x r - Fx t r) = X - 2 * ip (Fx x) (Fx t) + ip (Fx t) (Fx t) := by
      rw [eu, ip_add cx (ct.smul (-1)) cu, ip_smul, ip_comm (Fx x), ip_comm (Fx t), ip_add cx (ct.smul (-1)) cx, ip_add cx (ct.smul (-1)) ct, ip_smul, ip_smul, ip_comm (Fx t) (Fx x)]; ring
    have cd : Cl (fun r => d * Fx x r + (-1) * Fx t r) := (cx.smul d).add (ct.smul (-1))
    have q2 := ip_self_nonneg (fun r => d * Fx x r + (-1) * Fx t r)
    have e2 : ip (fun r => d * Fx x r + (-1) * Fx t r) (fun r => d * Fx x r + (-1) * Fx t r) = d^2 * X - 2 * d * ip (Fx x) (Fx t) + ip (Fx t) (Fx t) := by
      rw [ip_add (cx.smul d) (ct.smul (-1)) cd, ip_smul, ip_smul, ip_comm (Fx x), ip_comm (Fx t), ip_add (cx.smul d) (ct.smul (-1)) cx, ip_add (cx.smul d) (ct.smul (-1)) ct, ip_smul, ip_smul, ip_smul, ip_smul, ip_comm (Fx t) (Fx x)]; ring
    rw [e2] at q2
    rw [e1] at q
    have T := ip_F_self tp
    have T0 := ip_self_nonneg (Fx t)
    have T1 : ip (Fx t) (Fx t) ≤ d^2/2 := by
      rw [T]
      have : 0 ≤ 1 / f0 (-t)^2 := by positivity
      calc _ ≤ 1 / (2 * t) := by gcongr; linarith
        _ = d^2/2 := by rw [ht]; field_simp
    set P := ip (Fx x) (Fx t)
    have q3 : d * (2 * P) ≤ d * (d * X + d/2) := by nlinarith
    have q4 := le_of_mul_le_mul_left q3 hd
    linarith
  have low : X ≤ ∑' k, s k := by
    have t : Tendsto (fun d:ℝ => X * (1 - d) - d/2) (𝓝[>] 0) (𝓝 X) := by
      have : Continuous (fun d:ℝ => X * (1 - d) - d/2) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply le_of_tendsto t
    have hh : (0:ℝ) < Real.sqrt (1/x) := Real.sqrt_pos.2 (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hh] with d hd
    apply low2 d hd.1
    have hd1 := hd.1
    rw [le_div_iff₀ (by positivity)]
    have : d^2 ≤ 1/x := by
      have a := Real.sq_sqrt (show 0 ≤ 1/x by positivity)
      have := pow_le_pow_left₀ hd.1.le hd.2.le 2
      linarith
    calc x * d^2 ≤ x * (1/x) := by gcongr
      _ = 1 := by field_simp
  have eq : ∑' k, s k = X := le_antisymm up low
  have H := ssum.hasSum.div_const 2
  rw [eq, hF] at H
  have g1 : (fun k => (1 / (4 * l k * f1 (l k)^2)) / (l k + x)^2) = fun k => s k / 2 := by
    ext k
    have a1 := h0 k
    have a2 := h1 k
    have a3 : l k + x ≠ 0 := by positivity
    simp only [hs, he]
    first
      | (field_simp; done)
      | (field_simp; norm_num; done)
      | (field_simp; ring)
  have g2 : (1 - 1 / f0 (-x)^2) / (4 * x) = (1 - 1 / f0 (-x)^2) / (2 * x) / 2 := by ring
  rw [g1, g2]; exact H

lemma tail_bd (c : ℕ → ℝ) (hc : cb c) (y : ℝ) (M : ℕ) (K : ℝ) (hK : ∀ m, |c (m+M) * y^(m+M)| ≤ K * (1/8)^m) :
    |pF c y - ∑ m ∈ Finset.range M, c m * y^m| ≤ K * (8/7) := by
  have h := (cb_summ hc y).sum_add_tsum_nat_add M
  have e : pF c y - ∑ m ∈ Finset.range M, c m * y^m = ∑' m, c (m+M) * y^(m+M) := by unfold pF; linarith
  rw [e, ← Real.norm_eq_abs]
  apply tsum_of_norm_bounded _ hK
  have := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num)).mul_left K
  rw [show (1 - 1/8 : ℝ)⁻¹ = 8/7 by norm_num] at this
  exact this

lemma cs_succ (m : ℕ) : cs cJ (m+1) = - cs cJ m / (4 * (m+1)*(m+2)) := by
  unfold cs; rw [cJ_succ (m+1)]; push_cast; field_simp; ring

lemma f0_six : f0 6 < 0 := by
  have h := tail_bd cJ cb_cJ 6 4 (6^4/147456) (by
    intro m
    induction m with
    | zero => simp [cJ, Nat.factorial]; norm_num [abs_of_pos]
    | succ m ih =>
      have e : cJ (m+1+4) * 6^(m+1+4) = - (cJ (m+4) * 6^(m+4)) * (6 / (4 * ((m:ℝ)+5)^2)) := by
        rw [show m+1+4 = (m+4)+1 by ring, cJ_succ]; push_cast
        have : (m:ℝ)+4+1 ≠ 0 := by positivity
        have : (m:ℝ)+5 ≠ 0 := by positivity
        field_simp; ring
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 6 / (4 * ((m:ℝ)+5)^2)), pow_succ (1/8:ℝ), ← mul_assoc]
      apply mul_le_mul ih _ (by positivity) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have := (abs_le.1 h).2
  simp [Finset.sum_range_succ, cJ, Nat.factorial] at this
  unfold f0
  norm_num at this ⊢
  linarith

lemma f1_bd (y : ℝ) (h0 : 0 < y) (h6 : y ≤ 6) : 2 * (y * f1 y)^2 < 1 := by
  have h := tail_bd (cs cJ) cb_cJ1 y 3 (y^3/36864) (by
    intro m
    induction m with
    | zero =>
      simp [cs, cJ, Nat.factorial]
      rw [abs_of_pos h0]; apply le_of_eq; norm_num; ring
    | succ m ih =>
      have e : cs cJ (m+1+3) * y^(m+1+3) = - (cs cJ (m+3) * y^(m+3)) * (y / (4 * ((m:ℝ)+4)*(m+5))) := by
        rw [show m+1+3 = (m+3)+1 by ring, cs_succ]; push_cast
        have : (m:ℝ)+3+1 ≠ 0 := by positivity
        have : (m:ℝ)+3+2 ≠ 0 := by positivity
        have : (m:ℝ)+4 ≠ 0 := by positivity
        have : (m:ℝ)+5 ≠ 0 := by positivity
        field_simp; ring
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < y / (4 * ((m:ℝ)+4)*(m+5))), pow_succ (1/8:ℝ), ← mul_assoc]
      apply mul_le_mul ih _ (by positivity) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  obtain ⟨a, b⟩ := abs_le.1 h
  have e : ∑ m ∈ Finset.range 3, cs cJ m * y^m = -1/4 + y/32 - y^2/768 := by
    simp [Finset.sum_range_succ, cs, cJ, Nat.factorial]; ring
  rw [e] at a b
  change _ ≤ f1 y - _ at a
  change f1 y - _ ≤ _ at b
  have y2 : y^2 ≤ 36 := by nlinarith
  have y3 : y^3 ≤ 216 := by nlinarith [mul_nonneg h0.le (sub_nonneg.2 y2)]
  have lo : -(7/10) ≤ y * f1 y := by
    have : -1/4 + y/32 - y^2/768 - y^3/36864*(8/7) ≤ f1 y := by linarith
    have h2 := mul_le_mul_of_nonneg_left this h0.le
    refine le_trans ?_ h2
    have k1 : y * (y^3/36864*(8/7)) ≤ y * (216/36864*(8/7)) := by gcongr
    have k2 : -(7/10) ≤ y * (-1/4 + y/32 - y^2/768) - y * (216/36864*(8/7)) := by
      have p : 0 ≤ 6 - y := by linarith
      nlinarith [mul_nonneg p (sq_nonneg (y - 8)), mul_nonneg p (sq_nonneg (y-6)), mul_nonneg p h0.le, mul_nonneg p p, mul_nonneg (mul_nonneg p p) h0.le]
    linarith
  have hi : y * f1 y ≤ 7/10 := by
    have : f1 y ≤ -1/4 + y/32 - y^2/768 + y^3/36864*(8/7) := by linarith
    have : f1 y ≤ 0 := by nlinarith [sq_nonneg y]
    nlinarith
  nlinarith

open Filter Topology in
lemma l_lim (l : ℕ → ℝ) (hm : StrictMono l) (h0 : ∀ k, 0 < l k) (hz : ∀ k, f0 (l k) = 0)
    (hen : ∀ y, 0 < y → f0 y = 0 → ∃ k, l k = y) : Tendsto l atTop atTop := by
  rcases tendsto_of_monotone hm.monotone with h | ⟨L, h⟩
  · exact h
  · exfalso
    have h1 : ∀ k, l k ≤ L := fun k => hm.monotone.ge_of_tendsto h k
    have h2 : Tendsto (fun k => f0 (l k)) atTop (𝓝 (f0 L)) := (f0_cont.tendsto L).comp h
    simp only [hz] at h2
    have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
    obtain ⟨k, hk⟩ := hen L ((h0 0).trans_le (h1 0)) h3
    have := hm (Nat.lt_succ_self k)
    have := h1 (k+1)
    linarith

lemma first_le (l : ℕ → ℝ) (hm : StrictMono l) (hen : ∀ y, 0 < y → f0 y = 0 → ∃ k, l k = y) : l 0 ≤ 6 := by
  have : (0:ℝ) ∈ Set.Ioo (f0 6) (f0 0) := ⟨f0_six, by rw [f0_zero]; norm_num⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 6 by norm_num) f0_cont.continuousOn this
  obtain ⟨k, hk⟩ := hen y hy.1 hy0
  have := hm.monotone (Nat.zero_le k)
  linarith [hy.2]

open Filter Topology in
lemma asym (l : ℕ → ℝ) (hm : StrictMono l) (h0 : ∀ k, 0 < l k) (hz : ∀ k, f0 (l k) = 0) (h1 : ∀ k, f1 (l k) ≠ 0)
    (hen : ∀ y, 0 < y → f0 y = 0 → ∃ k, l k = y) (hlt : Tendsto l atTop atTop) (a : ℕ → ℝ) (ha : ∀ k, a k = 1 / (4 * l k * f1 (l k)^2)) :
    ∃ μ : ℝ, (∀ k, μ * (l (k+1) - l k) < a k + a (k+1)) ∧
     Tendsto (fun k => a (k+1) - a k) atTop (𝓝 (Real.pi^2 * μ)) ∧
     Tendsto (fun k => (l (k+1) - l k)^2 / (l k + l (k+1))) atTop (𝓝 (2 * Real.pi^2)) ∧
     Tendsto (fun k => (a k + a (k+1)) / (l (k+1) - l k)) atTop (𝓝 μ) := by
  obtain ⟨H, H1, H2, n, hn, hH, L1, L2⟩ := Hex
  obtain ⟨Θ, E, dΘ, hE, hπ⟩ := phase H H1 H2 n hn hH
  have pi := Real.pi_pos
  have Ep : 0 < E := by
    have := hE (l 0) (h0 0) (hz 0)
    have a1 := h0 0; have a2 := h1 0; have a3 := (hH _ a1).1
    have : 0 < n^2 * E := by rw [← this]; positivity
    exact (pos_iff_pos_of_mul_pos this).1 (by positivity)
  set κ := 1 / (n^2 * E) with hκ
  have κp : 0 < κ := by positivity
  have aH : ∀ k, a k = κ * H (l k) := by
    intro k
    have a1 := h0 k; have a2 := h1 k; have a3 := (hH _ a1).1
    rw [ha, hκ, ← hE (l k) a1 (hz k)]; field_simp
  have hh : ∀ k, l k < l (k+1) := fun k => hm (Nat.lt_succ_self k)
  have hP : ∀ k, Θ (l (k+1)) - Θ (l k) = Real.pi := by
    intro k
    apply hπ _ _ (h0 k) (hh k) (hz k) (h1 k) (hz (k+1))
    intro y hy1 hy2 hy
    obtain ⟨j, hj⟩ := hen y ((h0 k).trans hy1) hy
    rw [← hj] at hy1 hy2
    have := hm.lt_iff_lt.1 hy1; have := hm.lt_iff_lt.1 hy2; omega
  have ex1 : ∀ k, ∃ c, l k < c ∧ c < l (k+1) ∧ l (k+1) - l k = 2 * Real.pi / n * H c := by
    intro k
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope Θ (fun y => n / (2 * H y)) (hh k)
      (fun x hx => (dΘ x ((h0 k).trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx => dΘ x ((h0 k).trans hx.1))
    refine ⟨c, hc1.1, hc1.2, ?_⟩
    rw [hP k] at hc2
    have a1 := (hH c ((h0 k).trans hc1.1)).1
    have a2 : l (k+1) - l k ≠ 0 := by have := hh k; linarith
    field_simp at hc2 ⊢; linarith
  have ex2 : ∀ k, ∃ c, l k < c ∧ c < l (k+1) ∧ H (l (k+1)) - H (l k) = H1 c * (l (k+1) - l k) := by
    intro k
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope H H1 (hh k)
      (fun x hx => (hH x ((h0 k).trans_le hx.1)).2.2.1.continuousAt.continuousWithinAt) (fun x hx => (hH x ((h0 k).trans hx.1)).2.2.1)
    refine ⟨c, hc1.1, hc1.2, ?_⟩
    have a2 : l (k+1) - l k ≠ 0 := by have := hh k; linarith
    rw [hc2]; field_simp
  choose ξ x1 x2 x3 using ex1
  choose η y1 y2 y3 using ex2
  have ξ0 : ∀ k, 0 < ξ k := fun k => (h0 k).trans (x1 k)
  have η0 : ∀ k, 0 < η k := fun k => (h0 k).trans (y1 k)
  have ξt : Tendsto ξ atTop atTop := tendsto_atTop_mono (fun k => (x1 k).le) hlt
  have ηt : Tendsto η atTop atTop := tendsto_atTop_mono (fun k => (y1 k).le) hlt
  have lt' : Tendsto (fun k => l (k+1)) atTop atTop := (tendsto_add_atTop_iff_nat 1).2 hlt
  have mono : ∀ x y, 0 < x → x < y → H x < H y := by
    intro x y hx hxy
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope H H1 hxy
      (fun x' hx' => (hH x' (hx.trans_le hx'.1)).2.2.1.continuousAt.continuousWithinAt) (fun x' hx' => (hH x' (hx.trans hx'.1)).2.2.1)
    have a1 := (hH c (hx.trans hc1.1)).2.1
    have a2 : 0 < y - x := by linarith
    rw [hc2] at a1
    have := (div_pos_iff_of_pos_right a2).1 a1
    linarith
  have M1 := L1.comp ξt
  have M2 := L2.comp ηt
  have M3 := L1.comp hlt
  have M4 := L1.comp lt'
  -- ratio
  have ρ : Tendsto (fun k => l k / l (k+1)) atTop (𝓝 1) := by
    have sq : Tendsto (fun k => (Real.sqrt (l (k+1)))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp lt')
    have t := ((M4.mul sq).const_mul (2 * Real.pi / n)).const_sub 1
    simp only [mul_zero, sub_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds ?_ ?_
    · intro k
      have b1 := h0 (k+1)
      have b2 := mono _ _ (ξ0 k) (x2 k)
      have b3 := x3 k
      have b4 : 0 < Real.sqrt (l (k+1)) := Real.sqrt_pos.2 b1
      have b5 := Real.mul_self_sqrt b1.le
      show 1 - 2 * Real.pi / n * (H (l (k+1)) / Real.sqrt (l (k+1)) * (Real.sqrt (l (k+1)))⁻¹) ≤ l k / l (k+1)
      rw [← div_eq_mul_inv, div_div, b5, sub_le_iff_le_add, ← mul_div_assoc, ← add_div, le_div_iff₀ b1]
      have : 2 * Real.pi / n * H (ξ k) ≤ 2 * Real.pi / n * H (l (k+1)) := by gcongr
      linarith
    · intro k
      have b1 := h0 (k+1)
      show l k / l (k+1) ≤ 1
      rw [div_le_one b1]; exact (hh k).le
  have sqz : ∀ u v : ℕ → ℝ, (∀ k, l k ≤ u k ∧ u k ≤ l (k+1)) → (∀ k, l k ≤ v k ∧ v k ≤ l (k+1)) → Tendsto (fun k => u k / v k) atTop (𝓝 1) := by
    intro u v hu hv
    have t2 := ρ.inv₀ one_ne_zero
    rw [inv_one] at t2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ρ t2 ?_ ?_
    · intro k
      have := h0 k; have := hu k; have := hv k; have := hh k
      show l k / l (k+1) ≤ u k / v k
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      apply mul_le_mul <;> linarith
    · intro k
      have := h0 k; have := hu k; have := hv k; have := hh k
      show u k / v k ≤ (l k / l (k+1))⁻¹
      rw [inv_div, div_le_div_iff₀ (by linarith) (by linarith)]
      apply mul_le_mul <;> linarith
  have sξ : ∀ k, l k ≤ ξ k ∧ ξ k ≤ l (k+1) := fun k => ⟨(x1 k).le, (x2 k).le⟩
  have sη : ∀ k, l k ≤ η k ∧ η k ≤ l (k+1) := fun k => ⟨(y1 k).le, (y2 k).le⟩
  have sl : ∀ k, l k ≤ l k ∧ l k ≤ l (k+1) := fun k => ⟨le_refl _, (hh k).le⟩
  have sl' : ∀ k, l k ≤ l (k+1) ∧ l (k+1) ≤ l (k+1) := fun k => ⟨(hh k).le, le_refl _⟩
  have sqq : ∀ u v : ℕ → ℝ, (∀ k, l k ≤ u k ∧ u k ≤ l (k+1)) → (∀ k, l k ≤ v k ∧ v k ≤ l (k+1)) → Tendsto (fun k => Real.sqrt (u k) / Real.sqrt (v k)) atTop (𝓝 1) := by
    intro u v hu hv
    have := (Real.continuous_sqrt.tendsto 1).comp (sqz u v hu hv)
    rw [Real.sqrt_one] at this
    refine this.congr (fun k => ?_)
    have := h0 k; have := hu k
    exact Real.sqrt_div (by linarith) _
  refine ⟨κ * n / Real.pi, ?_, ?_, ?_, ?_⟩
  · intro k
    have t := trap H H1 H2 Θ n hn hH dΘ (l k) (l (k+1)) (h0 k) (hh k)
    rw [hP k] at t
    rw [aH, aH]
    calc κ * n / Real.pi * (l (k+1) - l k) < κ * n / Real.pi * (Real.pi / n * (H (l k) + H (l (k+1)))) := by gcongr
      _ = _ := by field_simp
  · have t := ((M1.mul M2).mul (sqq ξ η sξ sη)).const_mul (κ * (2 * Real.pi / n))
    have e : κ * (2 * Real.pi / n) * (n * (n/2) * 1) = Real.pi^2 * (κ * n / Real.pi) := by field_simp
    rw [e] at t
    refine t.congr (fun k => ?_)
    rw [aH, aH, ← mul_sub, y3 k, x3 k]
    have s1 : 0 < Real.sqrt (ξ k) := Real.sqrt_pos.2 (ξ0 k)
    have s2 : 0 < Real.sqrt (η k) := Real.sqrt_pos.2 (η0 k)
    simp only [Function.comp]; field_simp
  · have t := ((M1.pow 2).const_mul ((2 * Real.pi / n)^2)).div ((sqz l ξ sl sξ).add (sqz (fun k => l (k+1)) ξ sl' sξ)) (by norm_num)
    have e : (2 * Real.pi / n)^2 * n^2 / (1 + 1) = 2 * Real.pi^2 := by field_simp; norm_num
    rw [e] at t
    refine t.congr (fun k => ?_)
    rw [x3 k]
    have s1 : 0 < Real.sqrt (ξ k) := Real.sqrt_pos.2 (ξ0 k)
    have s2 := Real.sq_sqrt (ξ0 k).le
    have s3 := h0 k; have s4 := h0 (k+1); have s5 := ξ0 k
    show (2 * Real.pi / n)^2 * (H (ξ k) / Real.sqrt (ξ k))^2 / (l k / ξ k + l (k+1) / ξ k) = _
    rw [div_pow (H (ξ k)), s2]; field_simp
  · have t := (((M3.div M1 hn.ne').mul (sqq l ξ sl sξ)).add ((M4.div M1 hn.ne').mul (sqq (fun k => l (k+1)) ξ sl' sξ))).const_mul (κ * n / (2 * Real.pi))
    have e : κ * n / (2 * Real.pi) * (n / n * 1 + n / n * 1) = κ * n / Real.pi := by field_simp; norm_num
    rw [e] at t
    refine t.congr (fun k => ?_)
    rw [aH, aH, x3 k]
    have s1 : 0 < Real.sqrt (ξ k) := Real.sqrt_pos.2 (ξ0 k)
    have s2 : 0 < Real.sqrt (l k) := Real.sqrt_pos.2 (h0 k)
    have s3 : 0 < Real.sqrt (l (k+1)) := Real.sqrt_pos.2 (h0 (k+1))
    have s4 := (hH _ (ξ0 k)).1
    simp only [Function.comp, Pi.div_apply]; field_simp

open Filter Topology in
theorem main_aux (z : ℕ → ℝ) (hz : PositiveZeros z) :
    (∀ i, 0 < C z i) ∧ StrictMono (C z) ∧
    Filter.Tendsto (C z) Filter.atTop (nhds (Real.pi^2/12)) := by
  obtain ⟨zm, z0, zen⟩ := hz
  have lz : ∀ k, f0 (lambda z k) = 0 := fun k => by rw [← (z0 k).2.1, J0_eq]; rfl
  have l0 : ∀ k, 0 < lambda z k := fun k => by have := (z0 k).1; unfold lambda; positivity
  have lm : StrictMono (lambda z) := by
    intro i j hij; have := zm hij; have := (z0 i).1; unfold lambda; gcongr
  have l1 : ∀ k, f1 (lambda z k) ≠ 0 := by
    intro k h; apply (z0 k).2.2; rw [J1_eq]; unfold lambda at h; rw [h, mul_zero]
  have len : ∀ y, 0 < y → f0 y = 0 → ∃ k, lambda z k = y := by
    intro y hy hy0
    obtain ⟨k, hk⟩ := zen (Real.sqrt y) (Real.sqrt_pos.2 hy) (by rw [J0_eq, Real.sq_sqrt hy.le]; exact hy0)
    exact ⟨k, by unfold lambda; rw [hk, Real.sq_sqrt hy.le]⟩
  have ae : ∀ k, a z k = 1 / (4 * lambda z k * f1 (lambda z k)^2) := by
    intro k; unfold a; rw [J1_eq]; unfold lambda
    rw [inv_pow, ← one_div]; congr 1; ring
  have ap : ∀ k, 0 < a z k := by intro k; rw [ae]; have := l0 k; have := l1 k; positivity
  have lt := l_lim _ lm l0 lz len
  obtain ⟨μ, i1, i2, i3, i4⟩ := asym _ lm l0 lz l1 len lt (a z) ae
  have R := fun x hx => R_id _ lm l0 lz l1 len lt x hx
  simp only [← ae] at R
  have hR : Tendsto (fun x => x^2 * (∑' k, a z k / (lambda z k + x)^2 - 1/(4*x))) atTop (𝓝 0) := by
    have t : Tendsto (fun x:ℝ => 4 * x⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (4:ℝ)
    apply squeeze_zero_norm' _ t
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [(R x hx).tsum_eq]
    have h := f0_neg_lb hx.le
    have hp : 0 < f0 (-x) := by linarith
    have e : x^2 * ((1 - 1 / f0 (-x)^2) / (4 * x) - 1/(4*x)) = -(x / (4 * f0 (-x)^2)) := by field_simp; ring
    rw [e, norm_neg, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx]
    nlinarith [mul_le_mul h h (by positivity) hp.le]
  obtain ⟨g1, g2⟩ := seqL (lambda z) (a z) μ l0 lm lt i1 i2 i3 i4 (fun x hx => (R x hx).summable) hR
  have Cs : ∀ i, 2 * S z (i+1) + a z (i+1) - lambda z (i+1)/2 = (2 * S z i + a z i - lambda z i/2) + (a z i + a z (i+1) - (lambda z (i+1) - lambda z i)/2) := by
    intro i; unfold S; rw [Finset.sum_range_succ]; ring
  have Cm : StrictMono (fun i => 2 * S z i + a z i - lambda z i/2) := by
    apply strictMono_nat_of_lt_succ
    intro i; show _ < 2 * S z (i+1) + a z (i+1) - lambda z (i+1)/2
    rw [Cs]; linarith [g1 i]
  have C0 : 0 < 2 * S z 0 + a z 0 - lambda z 0/2 := by
    have b := f1_bd _ (l0 0) (first_le _ lm len)
    have S0 : S z 0 = 0 := by simp [S]
    have b1 := l0 0; have b2 := l1 0
    rw [S0, ae]
    have : lambda z 0/2 < 1 / (4 * lambda z 0 * f1 (lambda z 0)^2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  have St : Tendsto (S z) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_atTop_mono (fun i => ?_) (lt.atTop_div_const (show (0:ℝ) < 4 by norm_num))
    have h1 := Cm.monotone (Nat.zero_le i)
    have h2 : S z (i+1) = S z i + a z i := by unfold S; rw [Finset.sum_range_succ]
    linarith [ap i]
  refine ⟨?_, Cm, g2⟩
  intro i
  exact lt_of_lt_of_le C0 (Cm.monotone (Nat.zero_le i))

end Prove2MeBesselWeightLimits.Proof_k_positive_increasing

open Prove2MeBesselWeightLimits.Proof_k_positive_increasing

theorem solution (z : ℕ → ℝ) (hz : PositiveZeros z) :
    (∀ i, 0 < C z i) ∧ StrictMono (C z) ∧
    Filter.Tendsto (C z) Filter.atTop (nhds (Real.pi^2/12)) := by
  exact main_aux z hz
