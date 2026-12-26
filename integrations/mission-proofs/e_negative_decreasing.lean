-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeBesselWeightLimits.Proof_e_negative_decreasing.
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

namespace Prove2MeBesselWeightLimits.Proof_e_negative_decreasing

theorem ps_deriv (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ∑' m, c m * y ^ m) (∑' m : ℕ, ((m : ℝ) + 1) * c (m + 1) * y ^ m) y := by
  have hR : 0 < |y| + 1 := by positivity
  have hsu : Summable (fun m : ℕ => (m : ℝ) * (|y| + 1) ^ (m - 1) / (m.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial (|y| + 1)).congr ?_
    intro m
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  have hb : ∀ (m : ℕ) (x : ℝ), x ∈ Metric.ball (0 : ℝ) (|y| + 1) →
      ‖c m * ((m : ℝ) * x ^ (m - 1))‖ ≤ (m : ℝ) * (|y| + 1) ^ (m - 1) / (m.factorial : ℝ) := by
    intro m x hx
    have hx' : |x| ≤ |y| + 1 := by
      have := mem_ball_zero_iff.1 hx
      rw [Real.norm_eq_abs] at this
      exact this.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc |c m| * ((m : ℝ) * |x| ^ (m - 1)) ≤ 1 / (m.factorial : ℝ) * ((m : ℝ) * (|y| + 1) ^ (m - 1)) := by
          gcongr
          exact hc m
      _ = _ := by ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m x => c m * x ^ m)
    (g' := fun m x => c m * ((m : ℝ) * x ^ (m - 1))) (y₀ := 0) (y := y) hsu Metric.isOpen_ball
    (convex_ball (0 : ℝ) (|y| + 1)).isPreconnected
    (fun m x _ => (hasDerivAt_pow m x).const_mul (c m)) hb
    (Metric.mem_ball_self hR) ?_ ?_
  · refine h.congr_deriv ?_
    have hs : Summable (fun m : ℕ => c m * ((m : ℝ) * y ^ (m - 1))) :=
      Summable.of_norm_bounded hsu (fun m => hb m y (by simp))
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    apply tsum_congr
    intro m
    push_cast
    ring
  · refine summable_of_ne_finset_zero (s := {0}) ?_
    intro m hm
    have : m ≠ 0 := by simpa using hm
    simp [this]
  · simp

noncomputable def bc (m : ℕ) : ℝ := (-1) ^ m / (4 ^ m * (m.factorial : ℝ) ^ 2)

noncomputable def bw (y : ℝ) : ℝ := ∑' m, bc m * y ^ m

noncomputable def bd (y : ℝ) : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) * bc (m + 1) * y ^ m

theorem bc_abs (m : ℕ) : |bc m| = 1 / (4 ^ m * (m.factorial : ℝ) ^ 2) := by
  unfold bc
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

theorem bc_succ (m : ℕ) : ((m : ℝ) + 1) * (((m : ℝ) + 1) * bc (m + 1)) = - bc m / 4 := by
  unfold bc
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem bc_le (m : ℕ) : |(m : ℝ) * bc m| ≤ 1 / (m.factorial : ℝ) := by
  rw [abs_mul, bc_abs, Nat.abs_cast]
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
  have h2 : (m : ℝ) ≤ 4 ^ m := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul h2 h1 (by norm_num) (by positivity), sq_nonneg (m.factorial : ℝ), mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by norm_num) (by positivity)) (by positivity : (0:ℝ) ≤ m.factorial)]

theorem bc_le' (m : ℕ) : |bc m| ≤ 1 / (m.factorial : ℝ) := by
  rw [bc_abs]
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
  have h2 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_le_mul h2 h1 (by norm_num) (by positivity), mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by norm_num) (by positivity)) (by positivity : (0:ℝ) ≤ m.factorial)]

theorem bw_deriv (y : ℝ) : HasDerivAt bw (bd y) y := ps_deriv bc bc_le' y

theorem bc_summable (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) (y : ℝ) :
    Summable (fun m => c m * y ^ m) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |y|) ?_
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c m| * |y| ^ m ≤ 1 / (m.factorial : ℝ) * |y| ^ m := by gcongr; exact hc m
    _ = _ := by ring

theorem bp_deriv (y : ℝ) : HasDerivAt (fun y => y * bd y) (-bw y / 4) y := by
  have h := ps_deriv (fun m => (m : ℝ) * bc m) bc_le y
  convert h using 1
  · funext x
    rw [(bc_summable _ bc_le x).tsum_eq_zero_add]
    simp only [bd, Nat.cast_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    push_cast
    ring
  · have : ∀ m : ℕ, ((m : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) * bc (m + 1)) * y ^ m = (-1 / 4) * (bc m * y ^ m) := by
      intro m
      have := bc_succ m
      push_cast
      rw [this]
      ring
    simp only [this]
    rw [tsum_mul_left]
    simp only [bw]
    ring

theorem J0_eq (x : ℝ) : Prove2MeBesselWeightLimits.J0 x = bw (x ^ 2) := by
  unfold Prove2MeBesselWeightLimits.J0 bw bc
  apply tsum_congr
  intro m
  rw [div_pow, pow_mul, pow_mul]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← pow_mul, mul_comm 2 m, pow_mul]
  norm_num

theorem J1_eq (x : ℝ) : Prove2MeBesselWeightLimits.J1 x = -2 * x * bd (x ^ 2) := by
  unfold Prove2MeBesselWeightLimits.J1 bd bc
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (x / 2) ^ (2 * m + 1) = (x ^ 2) ^ m * x / (4 ^ m * 2) := by
    rw [pow_succ, pow_mul, div_pow, div_pow]
    norm_num
    ring
  rw [h3, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem bw_zero : bw 0 = 1 := by
  unfold bw
  rw [tsum_eq_single 0]
  · simp [bc]
  · intro m hm
    simp [hm]

theorem bw_cont : Continuous bw := continuous_iff_continuousAt.2 fun y => (bw_deriv y).continuousAt

theorem bc_succ_le (m : ℕ) : |((m : ℝ) + 1) * bc (m + 1)| ≤ 1 / (m.factorial : ℝ) := by
  have h := bc_le (m + 1)
  push_cast at h
  refine h.trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.le_succ m)

theorem bd_cont : Continuous bd := continuous_iff_continuousAt.2 fun y =>
  (ps_deriv (fun m => ((m : ℝ) + 1) * bc (m + 1)) bc_succ_le y).continuousAt

theorem bw_neg_ge (v : ℝ) (hv : 0 ≤ v) : 1 + v / 4 ≤ bw (-v) := by
  have hs := bc_summable bc bc_le' (-v)
  have hnn : ∀ m, 0 ≤ bc m * (-v) ^ m := by
    intro m
    have : bc m * (-v) ^ m = v ^ m / (4 ^ m * (m.factorial : ℝ) ^ 2) := by
      unfold bc
      rw [neg_pow v m, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow]
      norm_num
    rw [this]
    positivity
  have := hs.sum_le_tsum (Finset.range 2) (fun m _ => hnn m)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  refine le_trans (le_of_eq ?_) this
  simp [bc]
  ring

theorem bw_abs_le (y : ℝ) (hy : 0 ≤ y) : |bw y| ≤ 1 := by
  have hd : ∀ x, HasDerivAt (fun y => bw y ^ 2 + 4 * (y * bd y) * bd y)
      (-(4 * (bd x) ^ 2)) x ∨ x = 0 := by
    intro x
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      have h1 := bw_deriv x
      have h2 := bp_deriv x
      have h3 : HasDerivAt (fun y => bw y ^ 2 + 4 * ((y * bd y) ^ 2 / y))
          (2 * bw x * bd x + 4 * ((2 * (x * bd x) * (-bw x / 4) * x - (x * bd x) ^ 2 * 1) / x ^ 2)) x := by
        refine HasDerivAt.congr_deriv ((h1.pow 2).add (((h2.pow 2).div (hasDerivAt_id x) hx).const_mul 4)) ?_
        simp only [id, Pi.pow_apply]
        push_cast
        ring
      have h4 : (fun y => bw y ^ 2 + 4 * (y * bd y) * bd y) = (fun y => bw y ^ 2 + 4 * ((y * bd y) ^ 2 / y)) := by
        funext t
        by_cases ht : t = 0
        · simp [ht]
        · field_simp
      rw [h4]
      convert h3 using 1
      field_simp
      ring
  have hanti : AntitoneOn (fun y => bw y ^ 2 + 4 * (y * bd y) * bd y) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · have := bw_cont
      have := bd_cont
      fun_prop
    · intro x hx
      rw [interior_Ici] at hx
      exact ((hd x).resolve_right (ne_of_gt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [((hd x).resolve_right (ne_of_gt hx)).deriv]
      nlinarith [sq_nonneg (bd x)]
  have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp only [bw_zero] at h
  have h5 : 0 ≤ 4 * (y * bd y) * bd y := by
    have : 4 * (y * bd y) * bd y = 4 * y * (bd y) ^ 2 := by ring
    rw [this]; positivity
  rw [abs_le]
  constructor <;> nlinarith

theorem mono_aux (f f' : ℝ → ℝ) (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x) (hf' : ∀ x, 0 < x → 0 ≤ f' x)
    (y : ℝ) (hy : 0 ≤ y) : f 0 ≤ f y := by
  have : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact (hf x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hf x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf x (le_of_lt hx)).deriv]
      exact hf' x hx
  exact this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy

theorem bw_pos (y : ℝ) (hy : 0 ≤ y) (hy2 : y ≤ 5.7) : 0 < bw y := by
  have p1 : ∀ x, HasDerivAt (fun x : ℝ => x) 1 x := fun x => hasDerivAt_id x
  have p2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := fun x => by simpa using hasDerivAt_pow 2 x
  have p3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := fun x => by simpa using hasDerivAt_pow 3 x
  have a1 : ∀ x, 0 ≤ x → 0 ≤ x * bd x + x / 4 := by
    intro x hx
    have := mono_aux (fun x => x * bd x + x / 4) (fun x => -bw x / 4 + 1 / 4)
      (fun x _ => (bp_deriv x).add ((p1 x).div_const 4))
      (fun x hx => by have := (abs_le.1 (bw_abs_le x hx.le)).2; linarith) x hx
    simpa using this
  have a2 : ∀ x, 0 ≤ x → 1 - x / 4 ≤ bw x := by
    intro x hx
    have := mono_aux (fun x => bw x + x / 4) (fun x => bd x + 1 / 4)
      (fun x _ => (bw_deriv x).add ((p1 x).div_const 4))
      (fun x hx => by have := a1 x hx.le; by_contra h; push Not at h; nlinarith) x hx
    simp [bw_zero] at this
    linarith
  have a3 : ∀ x, 0 ≤ x → x * bd x ≤ -x / 4 + x ^ 2 / 32 := by
    intro x hx
    have := mono_aux (fun x => x ^ 2 / 32 - x / 4 - x * bd x) (fun x => 2 * x / 32 - 1 / 4 - -bw x / 4)
      (fun x _ => (((p2 x).div_const 32).sub ((p1 x).div_const 4)).sub (bp_deriv x))
      (fun x hx => by have := a2 x hx.le; linarith) x hx
    simp at this
    linarith
  have a4 : ∀ x, 0 ≤ x → bw x ≤ 1 - x / 4 + x ^ 2 / 64 := by
    intro x hx
    have := mono_aux (fun x => x ^ 2 / 64 - x / 4 - bw x) (fun x => 2 * x / 64 - 1 / 4 - bd x)
      (fun x _ => (((p2 x).div_const 64).sub ((p1 x).div_const 4)).sub (bw_deriv x))
      (fun x hx => by have := a3 x hx.le; by_contra h; push Not at h; nlinarith) x hx
    simp [bw_zero] at this
    linarith
  have a5 : ∀ x, 0 ≤ x → -x / 4 + x ^ 2 / 32 - x ^ 3 / 768 ≤ x * bd x := by
    intro x hx
    have := mono_aux (fun x => x * bd x - (x ^ 2 / 32 - x / 4 - x ^ 3 / 768))
      (fun x => -bw x / 4 - (2 * x / 32 - 1 / 4 - 3 * x ^ 2 / 768))
      (fun x _ => (bp_deriv x).sub ((((p2 x).div_const 32).sub ((p1 x).div_const 4)).sub ((p3 x).div_const 768)))
      (fun x hx => by have := a4 x hx.le; linarith) x hx
    simp at this
    linarith
  have a6 : ∀ x, 0 ≤ x → 1 - x / 4 + x ^ 2 / 64 - x ^ 3 / 2304 ≤ bw x := by
    intro x hx
    have := mono_aux (fun x => bw x - (x ^ 2 / 64 - x / 4 - x ^ 3 / 2304))
      (fun x => bd x - (2 * x / 64 - 1 / 4 - 3 * x ^ 2 / 2304))
      (fun x _ => (bw_deriv x).sub ((((p2 x).div_const 64).sub ((p1 x).div_const 4)).sub ((p3 x).div_const 2304)))
      (fun x hx => by have := a5 x hx.le; by_contra h; push Not at h; nlinarith) x hx
    simp [bw_zero] at this
    linarith
  have := a6 y hy
  have h7 : 0 < 1 - y / 4 + y ^ 2 / 64 - y ^ 3 / 2304 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg (y - 5.7)), mul_nonneg (sub_nonneg.2 hy2) hy, mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg y), sq_nonneg (y-5.7), mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg (y - 4))]
  linarith

theorem phi_deriv (c v : ℝ) : HasDerivAt (fun v => bw (c * v)) (c * bd (c * v)) v := by
  have h := (bw_deriv (c * v)).comp v ((hasDerivAt_id v).const_mul c)
  refine HasDerivAt.congr_deriv h ?_
  ring

theorem phi_p (c v : ℝ) : HasDerivAt (fun v => v * (c * bd (c * v))) (-c / 4 * bw (c * v)) v := by
  have h := (bp_deriv (c * v)).comp v ((hasDerivAt_id v).const_mul c)
  have e : (fun v => v * (c * bd (c * v))) = ((fun y => y * bd y) ∘ fun y => c * id y) := by
    funext x
    simp only [Function.comp, id]
    ring
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  ring

theorem phi_cont (c : ℝ) : Continuous (fun v => bw (c * v)) := bw_cont.comp (continuous_const.mul continuous_id)
theorem phid_cont (c : ℝ) : Continuous (fun v => bd (c * v)) := bd_cont.comp (continuous_const.mul continuous_id)

theorem orth (c d : ℝ) (hc : bw c = 0) (hd : bw d = 0) (hcd : c ≠ d) :
    ∫ v in (0:ℝ)..1, bw (c * v) * bw (d * v) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun v => (v * (c * bd (c * v))) * bw (d * v) - bw (c * v) * (v * (d * bd (d * v))))
    (f' := fun v => (-(c - d) / 4) * (bw (c * v) * bw (d * v))) ?_ ?_
  · rw [intervalIntegral.integral_const_mul] at h
    simp only [mul_one, hc, hd] at h
    have h2 : -(c - d) / 4 ≠ 0 := by
      have := sub_ne_zero.2 hcd
      intro h
      apply this
      linarith
    have : (-(c - d) / 4) * ∫ v in (0:ℝ)..1, bw (c * v) * bw (d * v) = 0 := by rw [h]; ring
    exact (mul_eq_zero.1 this).resolve_left h2
  · intro v _
    refine HasDerivAt.congr_deriv (((phi_p c v).mul (phi_deriv d v)).sub ((phi_deriv c v).mul (phi_p d v))) ?_
    ring
  · have := phi_cont c
    have := phi_cont d
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem normsq (c : ℝ) (hc0 : c ≠ 0) (hc : bw c = 0) :
    ∫ v in (0:ℝ)..1, bw (c * v) ^ 2 = 4 * c * bd c ^ 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun v => 4 / c * (v * (c * bd (c * v))) ^ 2 + v * bw (c * v) ^ 2)
    (f' := fun v => bw (c * v) ^ 2) ?_ ?_
  · rw [h]
    simp only [mul_one, hc]
    field_simp
    ring
  · intro v _
    refine HasDerivAt.congr_deriv ((((phi_p c v).pow 2).const_mul (4 / c)).add
      ((hasDerivAt_id v).mul ((phi_deriv c v).pow 2))) ?_
    simp only [id, Pi.pow_apply]
    push_cast
    field_simp
    ring
  · have := phi_cont c
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem ibp (c : ℝ) (g g' : ℝ → ℝ) (hg : ∀ v, HasDerivAt g (g' v) v) (hg' : Continuous g') (g1 : g 1 = 0) :
    ∫ v in (0:ℝ)..1, v * g' v * (c * bd (c * v)) = c / 4 * ∫ v in (0:ℝ)..1, g v * bw (c * v) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have c1 := phi_cont c
  have c2 := phid_cont c
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun v => g v * (v * (c * bd (c * v))))
    (f' := fun v => v * g' v * (c * bd (c * v)) - c / 4 * (g v * bw (c * v))) ?_ ?_
  · rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h
    simp only [g1] at h
    linarith
  · intro v _
    refine HasDerivAt.congr_deriv ((hg v).mul (phi_p c v)) ?_
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem quot_deriv (g f : ℝ → ℝ) (g' f' v : ℝ) (hg : HasDerivAt g g' v) (hf : HasDerivAt f f' v)
    (g0 : g v = 0) (f0 : f v = 0) (hf' : f' ≠ 0) : HasDerivAt (fun u => g u ^ 2 / f u) (g' ^ 2 / f') v := by
  rw [hasDerivAt_iff_tendsto_slope] at *
  refine ((hg.pow 2).div hf hf').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hs : u - v ≠ 0 := sub_ne_zero.2 hu
  simp only [slope, Pi.div_apply, Pi.pow_apply, vsub_eq_sub, smul_eq_mul, g0, f0, sub_zero]
  by_cases h : f u = 0
  · simp [h]
  · field_simp
    try simp

theorem picone (c : ℝ) (hc : 0 < c) (hd : ∀ y, 0 < y → bw y = 0 → bd y ≠ 0)
    (g g' : ℝ → ℝ) (hg : ∀ v, HasDerivAt g (g' v) v) (hg' : Continuous g') (g1 : g 1 = 0)
    (hn : ∀ v, 0 < v → v ≤ 1 → bw (c * v) = 0 → g v = 0) :
    0 ≤ ∫ v in (0:ℝ)..1, (v * g' v ^ 2 - c / 4 * g v ^ 2) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have ce : Continuous (fun v => v * g' v ^ 2 - c / 4 * g v ^ 2) := by fun_prop
  have hI : ∀ v, HasDerivAt (fun x => ∫ v in (0:ℝ)..x, (v * g' v ^ 2 - c / 4 * g v ^ 2))
      (v * g' v ^ 2 - c / 4 * g v ^ 2) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (ce.intervalIntegrable _ _)
      ce.stronglyMeasurable.stronglyMeasurableAtFilter ce.continuousAt
  have hΦ : ∀ v, 0 ≤ v → v ≤ 1 → ∃ D, 0 ≤ D ∧
      HasDerivAt (fun x => (∫ v in (0:ℝ)..x, (v * g' v ^ 2 - c / 4 * g v ^ 2)) -
        (x * (c * bd (c * x))) * (g x ^ 2 / bw (c * x))) D v := by
    intro v h0 h1
    by_cases hb : bw (c * v) = 0
    · have hv : 0 < v := by
        rcases h0.eq_or_lt with h | h
        · rw [← h] at hb
          simp [bw_zero] at hb
        · exact h
      have hgv := hn v hv h1 hb
      have hb' : c * bd (c * v) ≠ 0 := mul_ne_zero hc.ne' (hd _ (by positivity) hb)
      have q := quot_deriv g (fun v => bw (c * v)) _ _ v (hg v) (phi_deriv c v) hgv hb hb'
      refine ⟨0, le_rfl, HasDerivAt.congr_deriv ((hI v).sub ((phi_p c v).mul q)) ?_⟩
      simp only [hgv, hb]
      generalize c * bd (c * v) = D at *
      field_simp
      ring
    · refine ⟨v * (g' v - g v * (c * bd (c * v)) / bw (c * v)) ^ 2, by positivity,
        HasDerivAt.congr_deriv ((hI v).sub ((phi_p c v).mul (((hg v).pow 2).div (phi_deriv c v) hb))) ?_⟩
      simp only [Pi.pow_apply]
      push_cast
      generalize bw (c * v) = W at *
      generalize bd (c * v) = D at *
      field_simp
      ring
  have hm : MonotoneOn (fun x => (∫ v in (0:ℝ)..x, (v * g' v ^ 2 - c / 4 * g v ^ 2)) -
        (x * (c * bd (c * x))) * (g x ^ 2 / bw (c * x))) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro x hx
      obtain ⟨D, _, h⟩ := hΦ x hx.1 hx.2
      exact h.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨D, _, h⟩ := hΦ x hx.1.le hx.2.le
      exact h.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨D, h0, h⟩ := hΦ x hx.1.le hx.2.le
      rw [h.deriv]
      exact h0
  have := hm (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simpa [g1] using this

theorem Qstep (c d b : ℝ) (hd0 : d ≠ 0) (hd : bw d = 0) (g g' : ℝ → ℝ) (hg : ∀ v, HasDerivAt g (g' v) v)
    (hg' : Continuous g') (g1 : g 1 = 0) :
    ∫ v in (0:ℝ)..1, (v * (g' v + b * (d * bd (d * v))) ^ 2 - c / 4 * (g v + b * bw (d * v)) ^ 2) =
    (∫ v in (0:ℝ)..1, (v * g' v ^ 2 - c / 4 * g v ^ 2)) +
      (d - c) / 4 * (2 * b * (∫ v in (0:ℝ)..1, g v * bw (d * v)) + b ^ 2 * (4 * d * bd d ^ 2)) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have c1 := phi_cont d
  have c2 := phid_cont d
  have i1 := ibp d g g' hg hg' g1
  have i2 := ibp d (fun v => bw (d * v)) (fun v => d * bd (d * v)) (phi_deriv d) (by fun_prop) (by simpa using hd)
  have i3 := normsq d hd0 hd
  have i4 : ∫ v in (0:ℝ)..1, bw (d * v) * bw (d * v) = 4 * d * bd d ^ 2 := by
    rw [← i3]; congr 1; funext v; ring
  rw [i4] at i2
  have e : ∀ v, (v * (g' v + b * (d * bd (d * v))) ^ 2 - c / 4 * (g v + b * bw (d * v)) ^ 2) =
     (v * g' v ^ 2 - c / 4 * g v ^ 2) + ((2 * b) * (v * g' v * (d * bd (d * v))) +
      ((-(c / 4) * (2 * b)) * (g v * bw (d * v)) + (b ^ 2 * (v * (d * bd (d * v)) * (d * bd (d * v))) +
       (-(c / 4) * b ^ 2) * (bw (d * v) * bw (d * v))))) := by
    intro v; ring
  simp only [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul]
    rw [i1, i2, i4]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem Qsum {ι : Type} [DecidableEq ι] (c : ℝ) (d b : ι → ℝ) (hd0 : ∀ i, d i ≠ 0) (hd : ∀ i, bw (d i) = 0)
    (hinj : Function.Injective d) (s : Finset ι) :
    ∀ (g g' : ℝ → ℝ) (_ : ∀ v, HasDerivAt g (g' v) v) (_ : Continuous g') (_ : g 1 = 0),
    ∫ v in (0:ℝ)..1, (v * (g' v + ∑ i ∈ s, b i * (d i * bd (d i * v))) ^ 2
        - c / 4 * (g v + ∑ i ∈ s, b i * bw (d i * v)) ^ 2) =
    (∫ v in (0:ℝ)..1, (v * g' v ^ 2 - c / 4 * g v ^ 2)) +
      ∑ i ∈ s, (d i - c) / 4 * (2 * b i * (∫ v in (0:ℝ)..1, g v * bw (d i * v)) + b i ^ 2 * (4 * d i * bd (d i) ^ 2)) := by
  induction s using Finset.induction_on with
  | empty => intro g g' _ _ _; simp
  | insert j s hj ih =>
    intro g g' hg hg' g1
    have cg : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
    have c2 := phid_cont (d j)
    have c1 := phi_cont (d j)
    have h := ih (fun v => g v + b j * bw (d j * v)) (fun v => g' v + b j * (d j * bd (d j * v)))
      (fun v => (hg v).add ((phi_deriv (d j) v).const_mul (b j))) (by fun_prop) (by simp [g1, hd])
    rw [Qstep c (d j) (b j) (hd0 j) (hd j) g g' hg hg' g1] at h
    simp only [Finset.sum_insert hj, ← add_assoc]
    rw [h, add_assoc, add_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have hij : j ≠ i := fun h => hj (h ▸ hi)
    have c3 := phi_cont (d i)
    have : ∫ v in (0:ℝ)..1, (g v + b j * bw (d j * v)) * bw (d i * v) = ∫ v in (0:ℝ)..1, g v * bw (d i * v) := by
      have e : ∀ v, (g v + b j * bw (d j * v)) * bw (d i * v) = g v * bw (d i * v) + b j * (bw (d j * v) * bw (d i * v)) := by
        intro v; ring
      simp only [e]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        orth _ _ (hd j) (hd i) (fun h => hij (hinj h))]
      ring
    rw [this]

theorem bcompl (l : ℕ → ℝ) (hl0 : ∀ k, 0 < l k) (hlm : StrictMono l) (hz : ∀ k, bw (l k) = 0)
    (hall : ∀ y, 0 < y → bw y = 0 → ∃ k, l k = y) (hd : ∀ y, 0 < y → bw y = 0 → bd y ≠ 0)
    (n : ℕ) (g g' : ℝ → ℝ) (hg : ∀ v, HasDerivAt g (g' v) v) (hg' : Continuous g') (g1 : g 1 = 0) :
    (∫ v in (0:ℝ)..1, g v ^ 2) - ∑ k ∈ Finset.range n, (∫ v in (0:ℝ)..1, g v * bw (l k * v)) ^ 2 / (4 * l k * bd (l k) ^ 2)
      ≤ 4 * (∫ v in (0:ℝ)..1, v * g' v ^ 2) / l n := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have hN : ∀ k, 0 < 4 * l k * bd (l k) ^ 2 := fun k => by
    have := hd _ (hl0 k) (hz k)
    have := hl0 k
    positivity
  have hln := hl0 n
  -- positivity for combinations vanishing at the nodes
  have key : ∀ (f f' : ℝ → ℝ) (_ : ∀ v, HasDerivAt f (f' v) v) (_ : Continuous f') (_ : f 1 = 0) (b : Fin n → ℝ),
      (∀ j : Fin n, f (l j / l n) + ∑ i, b i * bw (l i * (l j / l n)) = 0) →
      0 ≤ (∫ v in (0:ℝ)..1, (v * f' v ^ 2 - l n / 4 * f v ^ 2)) +
        ∑ i : Fin n, (l i - l n) / 4 * (2 * b i * (∫ v in (0:ℝ)..1, f v * bw (l i * v)) + b i ^ 2 * (4 * l i * bd (l i) ^ 2)) := by
    intro f f' hf hf' f1 b hb
    rw [← Qsum (l n) (fun i : Fin n => l i) b (fun i => (hl0 i).ne') (fun i => hz i)
      (fun i j h => Fin.ext (hlm.injective h)) Finset.univ f f' hf hf' f1]
    apply picone (l n) hln hd (fun v => f v + ∑ i : Fin n, b i * bw (l i * v))
      (fun v => f' v + ∑ i : Fin n, b i * (l i * bd (l i * v)))
    · intro v
      exact (hf v).add (HasDerivAt.fun_sum fun i _ => (phi_deriv (l i) v).const_mul (b i))
    · refine hf'.add (continuous_finset_sum _ fun i _ => ?_)
      have := phid_cont (l i)
      fun_prop
    · simp [f1, hz]
    · intro v hv hv1 hv2
      obtain ⟨k, hk⟩ := hall _ (by positivity) hv2
      have hvk : v = l k / l n := by rw [hk]; field_simp
      rcases lt_or_ge k n with h | h
      · rw [hvk]
        exact hb ⟨k, h⟩
      · have h2 : l n ≤ l k := hlm.monotone h
        have : v = 1 := by
          apply le_antisymm hv1
          rw [hvk, le_div_iff₀ hln]
          linarith
        simp [this, f1, hz]
  let M : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun b j => ∑ i, b i * bw (l i * (l j / l n))
      map_add' := by
        intro x y; funext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro x y; funext j
        simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h := key (fun _ => 0) (fun _ => 0) (fun v => hasDerivAt_const v 0) continuous_const rfl b (by
      intro j
      have := congrFun hb j
      simpa [M] using this)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_mul,
      intervalIntegral.integral_zero, zero_add] at h
    have h2 : ∀ i ∈ Finset.univ, (l (i : Fin n) - l n) / 4 * (b i ^ 2 * (4 * l i * bd (l i) ^ 2)) ≤ 0 := by
      intro i _
      have := hlm i.2
      have := hN i
      apply mul_nonpos_of_nonpos_of_nonneg
      · linarith
      · positivity
    have h3 := (Finset.sum_eq_zero_iff_of_nonpos h2).1 (le_antisymm (Finset.sum_nonpos h2) h)
    funext i
    have h4 := h3 i (Finset.mem_univ i)
    have h5 := hlm i.2
    have h6 := hN i
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · rcases mul_eq_zero.1 h with h | h
      · simpa using h
      · linarith
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 hinj) (fun j => - g (l j / l n))
  have h := key g g' hg hg' g1 b (by
    intro j
    have := congrFun hb j
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this]; ring)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h
  have h2 : ∑ i : Fin n, (l i - l n) / 4 * (2 * b i * (∫ v in (0:ℝ)..1, g v * bw (l i * v)) + b i ^ 2 * (4 * l i * bd (l i) ^ 2))
      ≤ ∑ i : Fin n, l n / 4 * ((∫ v in (0:ℝ)..1, g v * bw (l i * v)) ^ 2 / (4 * l i * bd (l i) ^ 2)) := by
    apply Finset.sum_le_sum
    intro i _
    have h5 := hlm i.2
    have h6 := hN i
    have h7 := hl0 i
    set N := 4 * l i * bd (l i) ^ 2
    set X := ∫ v in (0:ℝ)..1, g v * bw (l i * v)
    have e : 2 * b i * X + b i ^ 2 * N = (b i * N + X) ^ 2 / N - X ^ 2 / N := by
      field_simp
      ring
    rw [e]
    have a1 : 0 ≤ (b i * N + X) ^ 2 / N := by positivity
    have a2 : 0 ≤ X ^ 2 / N := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 h5.le) a1, mul_nonneg h7.le a2]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (∫ v in (0:ℝ)..1, g v * bw (l k * v)) ^ 2 / (4 * l k * bd (l k) ^ 2)) n] at h2
  rw [le_div_iff₀ hln]
  nlinarith

theorem bessel_ineq (l : ℕ → ℝ) (hl0 : ∀ k, 0 < l k) (hlm : StrictMono l) (hz : ∀ k, bw (l k) = 0)
    (hd : ∀ y, 0 < y → bw y = 0 → bd y ≠ 0)
    (s : Finset ℕ) (g g' : ℝ → ℝ) (hg : ∀ v, HasDerivAt g (g' v) v) (hg' : Continuous g') (g1 : g 1 = 0) :
    ∑ k ∈ s, (∫ v in (0:ℝ)..1, g v * bw (l k * v)) ^ 2 / (4 * l k * bd (l k) ^ 2) ≤ ∫ v in (0:ℝ)..1, g v ^ 2 := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have hN : ∀ k, 0 < 4 * l k * bd (l k) ^ 2 := fun k => by
    have := hd _ (hl0 k) (hz k)
    have := hl0 k
    positivity
  set X := fun k => ∫ v in (0:ℝ)..1, g v * bw (l k * v) with hX
  have h := fun c => Qsum c l (fun k => - X k / (4 * l k * bd (l k) ^ 2)) (fun i => (hl0 i).ne') hz hlm.injective s g g' hg hg' g1
  have h0 := h 0
  have h4 := h 4
  have c1 : Continuous (fun v => g v + ∑ i ∈ s, (- X i / (4 * l i * bd (l i) ^ 2)) * bw (l i * v)) := by
    refine cg.add (continuous_finset_sum _ fun i _ => ?_)
    have := phi_cont (l i)
    fun_prop
  have c2 : Continuous (fun v => g' v + ∑ i ∈ s, (- X i / (4 * l i * bd (l i) ^ 2)) * (l i * bd (l i * v))) := by
    refine hg'.add (continuous_finset_sum _ fun i _ => ?_)
    have := phid_cont (l i)
    fun_prop
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h0 h4
  have hpos : 0 ≤ ∫ v in (0:ℝ)..1, (g v + ∑ i ∈ s, (- X i / (4 * l i * bd (l i) ^ 2)) * bw (l i * v)) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun v _ => sq_nonneg _)
  have e : ∀ c, ∑ i ∈ s, (l i - c) / 4 * (2 * (- X i / (4 * l i * bd (l i) ^ 2)) * X i + (- X i / (4 * l i * bd (l i) ^ 2)) ^ 2 * (4 * l i * bd (l i) ^ 2))
      = - ∑ i ∈ s, l i / 4 * (X i ^ 2 / (4 * l i * bd (l i) ^ 2)) + c / 4 * ∑ i ∈ s, X i ^ 2 / (4 * l i * bd (l i) ^ 2) := by
    intro c
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := (hN i).ne'
    generalize 4 * l i * bd (l i) ^ 2 = N at *
    field_simp
    ring
  have e0 := e 0
  have e4 := e 4
  simp only [hX] at e0 e4 h0 h4 hpos ⊢
  rw [e0] at h0
  rw [e4] at h4
  linarith

noncomputable def kk (σ ε t : ℝ) : ℝ := 1 / ((|t| + ε) * bw (-σ * |t|) ^ 2)
noncomputable def JJ (σ ε v : ℝ) : ℝ := ∫ t in v..1, kk σ ε t
noncomputable def ff (σ ε v : ℝ) : ℝ := bw (-σ * v) * JJ σ ε v
noncomputable def ff' (σ ε v : ℝ) : ℝ := (-σ * bd (-σ * v)) * JJ σ ε v - bw (-σ * v) * kk σ ε v

theorem II_ge (σ v : ℝ) (hσ : 0 < σ) (hv : 0 ≤ v) : 1 ≤ bw (-σ * v) := by
  have h := bw_neg_ge (σ * v) (by positivity)
  have : 0 ≤ σ * v := by positivity
  rw [neg_mul]
  linarith

theorem kk_cont (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) : Continuous (kk σ ε) := by
  unfold kk
  have := phi_cont (-σ)
  have h2 : Continuous (fun t : ℝ => bw (-σ * |t|)) := this.comp continuous_abs
  refine continuous_const.div (by fun_prop) ?_
  intro t
  have := II_ge σ |t| hσ (abs_nonneg t)
  have := abs_nonneg t
  positivity

theorem JJ_deriv (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) (v : ℝ) : HasDerivAt (JJ σ ε) (-kk σ ε v) v :=
  intervalIntegral.integral_hasDerivAt_left ((kk_cont σ ε hσ hε).intervalIntegrable _ _)
    (kk_cont σ ε hσ hε).stronglyMeasurable.stronglyMeasurableAtFilter (kk_cont σ ε hσ hε).continuousAt

theorem JJ_cont (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) : Continuous (JJ σ ε) :=
  continuous_iff_continuousAt.2 fun y => (JJ_deriv σ ε hσ hε y).continuousAt

theorem ff_deriv (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) (v : ℝ) : HasDerivAt (ff σ ε) (ff' σ ε v) v := by
  refine HasDerivAt.congr_deriv ((phi_deriv (-σ) v).mul (JJ_deriv σ ε hσ hε v)) ?_
  unfold ff'
  ring

theorem ff'_cont (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) : Continuous (ff' σ ε) := by
  unfold ff'
  have := phi_cont (-σ)
  have := phid_cont (-σ)
  have := JJ_cont σ ε hσ hε
  have := kk_cont σ ε hσ hε
  fun_prop

theorem ff_one (σ ε : ℝ) : ff σ ε 1 = 0 := by simp [ff, JJ]

theorem kk_eq (σ ε t : ℝ) (ht : 0 ≤ t) : kk σ ε t = 1 / ((t + ε) * bw (-σ * t) ^ 2) := by
  rw [kk, abs_of_nonneg ht]

theorem vf_deriv (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) (v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun v => v * ff' σ ε v) (σ / 4 * ff σ ε v - ε / ((v + ε) ^ 2 * bw (-σ * v))) v := by
  have hI : bw (-σ * v) ≠ 0 := by have := II_ge σ v hσ hv.le; positivity
  have hve : v + ε ≠ 0 := by positivity
  have h1 := (phi_p (-σ) v).mul (JJ_deriv σ ε hσ hε v)
  have h2 : HasDerivAt (fun t => t / ((t + ε) * bw (-σ * t)))
      ((1 * ((v + ε) * bw (-σ * v)) - v * (1 * bw (-σ * v) + (v + ε) * (-σ * bd (-σ * v)))) / ((v + ε) * bw (-σ * v)) ^ 2) v :=
    (hasDerivAt_id v).div (((hasDerivAt_id v).add_const ε).mul (phi_deriv (-σ) v)) (mul_ne_zero hve hI)
  have h3 := (h1.sub h2).congr_of_eventuallyEq (f₁ := fun v => v * ff' σ ε v) (by
    filter_upwards [lt_mem_nhds hv] with t ht
    have hI : bw (-σ * t) ≠ 0 := by have := II_ge σ t hσ ht.le; positivity
    have hve : t + ε ≠ 0 := by positivity
    simp only [ff', Pi.sub_apply, Pi.mul_apply]
    rw [kk_eq σ ε t ht.le]
    generalize bw (-σ * t) = W at *
    field_simp)
  refine HasDerivAt.congr_deriv h3 ?_
  rw [kk_eq σ ε v hv.le, ff]
  generalize bw (-σ * v) = W at *
  generalize bd (-σ * v) = D at *
  generalize JJ σ ε v = J at *
  field_simp
  ring

theorem src_cont (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ContinuousOn (fun v => ε / ((v + ε) ^ 2 * bw (-σ * v))) (Set.uIcc 0 1) := by
  have := phi_cont (-σ)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  have := II_ge σ v hσ hv.1
  have := hv.1
  positivity

theorem ff_coef (σ ε c : ℝ) (hσ : 0 < σ) (hε : 0 < ε) (hc : bw c = 0) :
    (c + σ) / 4 * ∫ v in (0:ℝ)..1, ff σ ε v * bw (c * v) =
      ∫ v in (0:ℝ)..1, ε / ((v + ε) ^ 2 * bw (-σ * v)) * bw (c * v) := by
  have cf : Continuous (ff σ ε) := continuous_iff_continuousAt.2 fun y => (ff_deriv σ ε hσ hε y).continuousAt
  have cf' := ff'_cont σ ε hσ hε
  have c1 := phi_cont c
  have c2 := phid_cont c
  have cs : IntervalIntegrable (fun v => ε / ((v + ε) ^ 2 * bw (-σ * v)) * bw (c * v)) MeasureTheory.volume 0 1 :=
    ((src_cont σ ε hσ hε).mul c1.continuousOn).intervalIntegrable
  have cs2 : IntervalIntegrable (fun v => (-(c + σ) / 4) * (ff σ ε v * bw (c * v))) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1) zero_le_one
    (f := fun v => ff σ ε v * (v * (c * bd (c * v))) - v * ff' σ ε v * bw (c * v))
    (f' := fun v => (-(c + σ) / 4) * (ff σ ε v * bw (c * v)) + ε / ((v + ε) ^ 2 * bw (-σ * v)) * bw (c * v))
    (Continuous.continuousOn (by fun_prop)) ?_ (cs2.add cs)
  · rw [intervalIntegral.integral_add cs2 cs, intervalIntegral.integral_const_mul] at h
    simp only [ff_one, mul_one, hc] at h
    linarith
  · intro v hv
    refine HasDerivAt.congr_deriv (((ff_deriv σ ε hσ hε v).mul (phi_p c v)).sub ((vf_deriv σ ε hσ hε v hv.1).mul (phi_deriv c v))) ?_
    ring

theorem ff_norm (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    σ / 4 * ∫ v in (0:ℝ)..1, ff σ ε v ^ 2 =
      (∫ v in (0:ℝ)..1, -2 * v * ff' σ ε v * (ε / ((v + ε) ^ 2 * bw (-σ * v)))) - (1 / ((1 + ε) * bw (-σ))) ^ 2 := by
  have cf : Continuous (ff σ ε) := continuous_iff_continuousAt.2 fun y => (ff_deriv σ ε hσ hε y).continuousAt
  have cf' := ff'_cont σ ε hσ hε
  have cs : IntervalIntegrable (fun v => -2 * v * ff' σ ε v * (ε / ((v + ε) ^ 2 * bw (-σ * v)))) MeasureTheory.volume 0 1 :=
    ((Continuous.continuousOn (by fun_prop)).mul (src_cont σ ε hσ hε)).intervalIntegrable
  have cs2 : IntervalIntegrable (fun v => (-σ / 4) * (ff σ ε v ^ 2)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1) zero_le_one
    (f := fun v => (v * ff' σ ε v) ^ 2 - σ / 4 * (v * ff σ ε v ^ 2))
    (f' := fun v => (-σ / 4) * (ff σ ε v ^ 2) + -2 * v * ff' σ ε v * (ε / ((v + ε) ^ 2 * bw (-σ * v))))
    (Continuous.continuousOn (by fun_prop)) ?_ (cs2.add cs)
  · rw [intervalIntegral.integral_add cs2 cs, intervalIntegral.integral_const_mul] at h
    have h1 : ff' σ ε 1 = - (1 / ((1 + ε) * bw (-σ))) := by
      have hI := II_ge σ 1 hσ zero_le_one
      rw [mul_one] at hI
      have : bw (-σ) ≠ 0 := by positivity
      simp only [ff', JJ, intervalIntegral.integral_same, mul_one, kk_eq σ ε 1 zero_le_one]
      field_simp
      ring
    simp only [ff_one, h1] at h
    linarith
  · intro v hv
    refine HasDerivAt.congr_deriv (((vf_deriv σ ε hσ hε v hv.1).pow 2).sub
      (((hasDerivAt_id v).mul ((ff_deriv σ ε hσ hε v).pow 2)).const_mul (σ / 4))) ?_
    simp only [id, Pi.pow_apply]
    push_cast
    ring

/-- the log bound -/
noncomputable def Lg (ε : ℝ) : ℝ := ∫ t in (0:ℝ)..1, 1 / (t + ε)

theorem inv_cont (ε : ℝ) (hε : 0 < ε) : ContinuousOn (fun t => 1 / (t + ε)) (Set.uIcc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  have := hv.1
  positivity

theorem Lg_eq (ε : ℝ) (hε : 0 < ε) : Lg ε = Real.log (1 + ε) - Real.log ε := by
  unfold Lg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (t + ε)) ?_ (inv_cont ε hε).intervalIntegrable]
  · simp
  · intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have := hv.1
    exact ((hasDerivAt_id v).add_const ε).log (by simp only [id]; positivity)

theorem Lg_lim : Filter.Tendsto (fun N : ℕ => (1 / ((N : ℝ) + 1)) * (1 + Lg (1 / ((N : ℝ) + 1))) ^ 2) Filter.atTop (nhds 0) := by
  have e : ∀ N : ℕ, Lg (1 / ((N : ℝ) + 1)) = Real.log ((N : ℝ) + 2) := by
    intro N
    rw [Lg_eq _ (by positivity), ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  simp only [e]
  have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 0)).tendsto_div_nhds_zero
  have hN : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 := ((h1.comp hN).add (h2.comp hN)).const_mul 4
  simp only [add_zero, mul_zero] at h3
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h3
  simp only [Function.comp, id, pow_zero]
  set L := Real.log ((N : ℝ) + 2)
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rw [← add_div, ← mul_div_assoc, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have a : (1 + L) ^ 2 ≤ 2 * (1 + L ^ 2) := by nlinarith [sq_nonneg (1 - L)]
  have b : (N : ℝ) + 2 ≤ 2 * (N + 1) := by linarith
  calc (1 + L) ^ 2 * ((N : ℝ) + 2) ≤ (2 * (1 + L ^ 2)) * (2 * (N + 1)) := by gcongr
    _ = _ := by ring

/-- integration by parts against an approximate delta -/
theorem delta (ε C : ℝ) (hε : 0 < ε) (G G' h h' : ℝ → ℝ)
    (hG : ∀ v ∈ Set.uIcc (0:ℝ) 1, HasDerivAt G (G' v) v) (hG' : ContinuousOn G' (Set.uIcc 0 1))
    (hh : ∀ v ∈ Set.uIcc (0:ℝ) 1, HasDerivAt h (h' v) v) (hh' : ContinuousOn h' (Set.uIcc 0 1))
    (hC : ∀ v ∈ Set.uIcc (0:ℝ) 1, |h v| ≤ C ∧ |h' v| ≤ C) (hC0 : 0 ≤ C)
    (hGb : ∀ v ∈ Set.uIcc (0:ℝ) 1, |G v| ≤ 2 * ε * (1 / (v + ε))) (G0 : G 0 = -1) :
    |(∫ v in (0:ℝ)..1, G' v * h v) - h 0| ≤ 2 * C * (ε * (1 + Lg ε) ^ 2) := by
  have cG : ContinuousOn G (Set.uIcc 0 1) := fun v hv => (hG v hv).continuousAt.continuousWithinAt
  have hp := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := 1) hG hh hG'.intervalIntegrable hh'.intervalIntegrable
  have ch : ContinuousOn h (Set.uIcc 0 1) := fun v hv => (hh v hv).continuousAt.continuousWithinAt
  have ii1 : IntervalIntegrable (fun v => G' v * h v) MeasureTheory.volume 0 1 := (hG'.mul ch).intervalIntegrable
  have ii2 : IntervalIntegrable (fun v => G v * h' v) MeasureTheory.volume 0 1 := (cG.mul hh').intervalIntegrable
  rw [intervalIntegral.integral_add ii1 ii2, G0] at hp
  have h1 : |G 1 * h 1| ≤ 2 * ε * C := by
    rw [abs_mul]
    have a := hGb 1 (by simp)
    have b : 1 / (1 + ε) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := (hC 1 (by simp)).1
    calc |G 1| * |h 1| ≤ (2 * ε * 1) * C := by
          gcongr
          exact a.trans (by gcongr)
      _ = _ := by ring
  have h2 : |∫ v in (0:ℝ)..1, G v * h' v| ≤ 2 * ε * C * Lg ε := by
    unfold Lg
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ((inv_cont ε hε).const_smul (2 * ε * C)).intervalIntegrable
    filter_upwards with v hv
    have hv' : v ∈ Set.uIcc (0:ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hv.1.le, hv.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hv0 := hv.1
    calc |G v| * |h' v| ≤ (2 * ε * (1 / (v + ε))) * C := by
          gcongr
          · exact hGb v hv'
          · exact (hC v hv').2
      _ = _ := by ring
  have hL : 0 ≤ Lg ε := by
    unfold Lg
    apply intervalIntegral.integral_nonneg zero_le_one
    intro v hv
    have := hv.1
    positivity
  have e : (∫ v in (0:ℝ)..1, G' v * h v) - h 0 = G 1 * h 1 - ∫ v in (0:ℝ)..1, G v * h' v := by linarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : 0 ≤ 2 * C * ε * (Lg ε + Lg ε ^ 2) := by positivity
  nlinarith

theorem Lg_nonneg (ε : ℝ) (hε : 0 < ε) : 0 ≤ Lg ε := by
  unfold Lg
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v hv
  have := hv.1
  positivity

theorem bdd_on (f : ℝ → ℝ) (hf : ContinuousOn f (Set.uIcc 0 1)) : ∃ C, 0 ≤ C ∧ ∀ v ∈ Set.uIcc (0:ℝ) 1, |f v| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf
  exact ⟨|C|, abs_nonneg _, fun v hv => (hC v hv).trans (le_abs_self C)⟩

theorem Xlim (σ c : ℝ) (hσ : 0 < σ) (hc : 0 < c) (hc0 : bw c = 0) :
    Filter.Tendsto (fun N : ℕ => ∫ v in (0:ℝ)..1, ff σ (1 / ((N:ℝ) + 1)) v * bw (c * v)) Filter.atTop (nhds (4 / (c + σ))) := by
  have hI : ∀ v ∈ Set.uIcc (0:ℝ) 1, bw (-σ * v) ≠ 0 := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have := II_ge σ v hσ hv.1
    positivity
  have c1 := phi_cont (-σ)
  have c2 := phid_cont (-σ)
  have c3 := phi_cont c
  have c4 := phid_cont c
  set h : ℝ → ℝ := fun v => bw (c * v) / bw (-σ * v)
  set h' : ℝ → ℝ := fun v => ((c * bd (c * v)) * bw (-σ * v) - bw (c * v) * (-σ * bd (-σ * v))) / bw (-σ * v) ^ 2
  have hh : ∀ v ∈ Set.uIcc (0:ℝ) 1, HasDerivAt h (h' v) v := fun v hv => (phi_deriv c v).div (phi_deriv (-σ) v) (hI v hv)
  have hh' : ContinuousOn h' (Set.uIcc 0 1) := ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) (fun v hv => pow_ne_zero 2 (hI v hv))
  obtain ⟨C1, hC1, hC1'⟩ := bdd_on h (fun v hv => (hh v hv).continuousAt.continuousWithinAt)
  obtain ⟨C2, hC2, hC2'⟩ := bdd_on h' hh'
  have h0 : h 0 = 1 := by simp [h, bw_zero]
  have main : ∀ N : ℕ, |(∫ v in (0:ℝ)..1, ff σ (1 / ((N:ℝ) + 1)) v * bw (c * v)) - 4 / (c + σ)| ≤
      4 / (c + σ) * (2 * (C1 + C2) * ((1 / ((N : ℝ) + 1)) * (1 + Lg (1 / ((N : ℝ) + 1))) ^ 2)) := by
    intro N
    have hε : 0 < 1 / ((N:ℝ) + 1) := by positivity
    generalize 1 / ((N:ℝ) + 1) = ε at *
    have hve : ∀ v ∈ Set.uIcc (0:ℝ) 1, 0 < v + ε := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have := hv.1
      positivity
    have d := delta ε (C1 + C2) hε (fun v => -(ε / (v + ε))) (fun v => ε / (v + ε) ^ 2) h h'
      (by
        intro v hv
        refine HasDerivAt.congr_deriv (((hasDerivAt_const v ε).div ((hasDerivAt_id v).add_const ε) (hve v hv).ne').neg) ?_
        have := (hve v hv).ne'
        simp only [id]
        field_simp
        ring)
      (ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => pow_ne_zero 2 (hve v hv).ne'))
      hh hh' (fun v hv => ⟨(hC1' v hv).trans (by linarith), (hC2' v hv).trans (by linarith)⟩) (by positivity)
      (by
        intro v hv
        have := hve v hv
        rw [abs_neg, abs_of_pos (by positivity), mul_one_div]
        gcongr
        linarith)
      (by simp [hε.ne'])
    have e := ff_coef σ ε c hσ hε hc0
    have e2 : ∫ v in (0:ℝ)..1, ε / ((v + ε) ^ 2 * bw (-σ * v)) * bw (c * v) = ∫ v in (0:ℝ)..1, ε / (v + ε) ^ 2 * h v := by
      apply intervalIntegral.integral_congr
      intro v hv
      have := hI v hv
      have := (hve v hv).ne'
      simp only [h]
      field_simp
    rw [← e2, ← e, h0] at d
    have hcs : 0 < c + σ := by positivity
    generalize (∫ v in (0:ℝ)..1, ff σ ε v * bw (c * v)) = X at *
    have e3 : X - 4 / (c + σ) = 4 / (c + σ) * ((c + σ) / 4 * X - 1) := by field_simp
    rw [e3, abs_mul, abs_of_pos (by positivity)]
    gcongr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) main ?_
  have := (Lg_lim.const_mul (2 * (C1 + C2))).const_mul (4 / (c + σ))
  simpa using this

theorem Xbd (σ ε c : ℝ) (hσ : 0 < σ) (hε : 0 < ε) (hc : 0 < c) (hc0 : bw c = 0) :
    |∫ v in (0:ℝ)..1, ff σ ε v * bw (c * v)| ≤ 4 / (c + σ) := by
  have e := ff_coef σ ε c hσ hε hc0
  have hcs : 0 < c + σ := by positivity
  have hve : ∀ v ∈ Set.uIcc (0:ℝ) 1, 0 < v + ε := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have := hv.1
    positivity
  have cc : ContinuousOn (fun v => ε / (v + ε) ^ 2) (Set.uIcc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => pow_ne_zero 2 (hve v hv).ne')
  have h1 : ∫ v in (0:ℝ)..1, ε / (v + ε) ^ 2 = 1 - ε / (1 + ε) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => -(ε / (v + ε))) ?_ cc.intervalIntegrable]
    · simp [hε.ne']; ring
    · intro v hv
      refine HasDerivAt.congr_deriv (((hasDerivAt_const v ε).div ((hasDerivAt_id v).add_const ε) (hve v hv).ne').neg) ?_
      have := (hve v hv).ne'
      simp only [id]
      field_simp
      ring
  have h2 : |∫ v in (0:ℝ)..1, ε / ((v + ε) ^ 2 * bw (-σ * v)) * bw (c * v)| ≤ 1 := by
    have : 0 ≤ ε / (1 + ε) := by positivity
    refine le_trans ?_ (show ∫ v in (0:ℝ)..1, ε / (v + ε) ^ 2 ≤ 1 by linarith)
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ cc.intervalIntegrable
    filter_upwards with v hv
    have hv0 := hv.1
    have hI := II_ge σ v hσ hv0.le
    have hb := bw_abs_le (c * v) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc ε / ((v + ε) ^ 2 * bw (-σ * v)) * |bw (c * v)| ≤ ε / ((v + ε) ^ 2 * 1) * 1 := by gcongr
      _ = _ := by ring
  rw [← e, abs_mul, abs_of_pos (by positivity)] at h2
  rw [le_div_iff₀ hcs]
  linarith

theorem Ylim (σ : ℝ) (hσ : 0 < σ) :
    Filter.Tendsto (fun N : ℕ => ∫ v in (0:ℝ)..1, ff σ (1 / ((N:ℝ) + 1)) v ^ 2) Filter.atTop
      (nhds (4 / σ * (1 - (1 / bw (-σ)) ^ 2))) := by
  have hI : ∀ v ∈ Set.uIcc (0:ℝ) 1, bw (-σ * v) ≠ 0 := by
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    have := II_ge σ v hσ hv.1
    positivity
  have c1 := phi_cont (-σ)
  have c2 := phid_cont (-σ)
  set h : ℝ → ℝ := fun v => 1 / bw (-σ * v) ^ 2 with hhdef
  set h' : ℝ → ℝ := fun v => (0 * bw (-σ * v) ^ 2 - 1 * (((2:ℕ):ℝ) * bw (-σ * v) ^ (2 - 1) * (-σ * bd (-σ * v)))) / (bw (-σ * v) ^ 2) ^ 2
  have hh : ∀ v ∈ Set.uIcc (0:ℝ) 1, HasDerivAt h (h' v) v := fun v hv =>
    (hasDerivAt_const v (1:ℝ)).div ((phi_deriv (-σ) v).pow 2) (pow_ne_zero 2 (hI v hv))
  have hh' : ContinuousOn h' (Set.uIcc 0 1) := ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) (fun v hv => pow_ne_zero 2 (pow_ne_zero 2 (hI v hv)))
  obtain ⟨C1, hC1, hC1'⟩ := bdd_on h (fun v hv => (hh v hv).continuousAt.continuousWithinAt)
  obtain ⟨C2, hC2, hC2'⟩ := bdd_on h' hh'
  obtain ⟨C3, hC3, hC3'⟩ := bdd_on (fun v => -σ * bd (-σ * v)) (Continuous.continuousOn (by fun_prop))
  have h0 : h 0 = 1 := by simp [h, bw_zero]
  have main : ∀ N : ℕ, |(∫ v in (0:ℝ)..1, -2 * v * ff' σ (1 / ((N:ℝ) + 1)) v * ((1 / ((N:ℝ) + 1)) / ((v + (1 / ((N:ℝ) + 1))) ^ 2 * bw (-σ * v)))) - 1| ≤
      (2 * (C1 + C2) + 2 * C3) * ((1 / ((N : ℝ) + 1)) * (1 + Lg (1 / ((N : ℝ) + 1))) ^ 2) := by
    intro N
    have hε : 0 < 1 / ((N:ℝ) + 1) := by positivity
    generalize 1 / ((N:ℝ) + 1) = ε at *
    have hve : ∀ v ∈ Set.uIcc (0:ℝ) 1, 0 < v + ε := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have := hv.1
      positivity
    have hv0 : ∀ v ∈ Set.uIcc (0:ℝ) 1, 0 ≤ v := by
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      exact hv.1
    have cG' : ContinuousOn (fun v => 2 * ε * v / (v + ε) ^ 3) (Set.uIcc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => pow_ne_zero 3 (hve v hv).ne')
    have d := delta ε (C1 + C2) hε (fun v => v ^ 2 / (v + ε) ^ 2 - 1) (fun v => 2 * ε * v / (v + ε) ^ 3) h h'
      (by
        intro v hv
        refine HasDerivAt.congr_deriv ((((hasDerivAt_id v).pow 2).div (((hasDerivAt_id v).add_const ε).pow 2) (pow_ne_zero 2 (hve v hv).ne')).sub_const 1) ?_
        have := (hve v hv).ne'
        simp only [id, Pi.pow_apply]
        push_cast
        field_simp
        ring)
      cG' hh hh' (fun v hv => ⟨(hC1' v hv).trans (by linarith), (hC2' v hv).trans (by linarith)⟩) (by positivity)
      (by
        intro v hv
        have h1 := hve v hv
        have h2 := hv0 v hv
        have e : v ^ 2 / (v + ε) ^ 2 - 1 = -(ε * (2 * v + ε) / (v + ε) ^ 2) := by field_simp; ring
        rw [e, abs_neg, abs_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) h1]
        have : 0 ≤ ε * (v + ε) * ε := by positivity
        nlinarith)
      (by simp)
    have cJ := JJ_cont σ ε hσ hε
    have cf' := ff'_cont σ ε hσ hε
    have csrc := src_cont σ ε hσ hε
    have hJ : ∀ v ∈ Set.uIcc (0:ℝ) 1, |JJ σ ε v| ≤ Lg ε := by
      intro v hv
      have hv' := hv
      rw [Set.uIcc_of_le zero_le_one] at hv'
      have ck := kk_cont σ ε hσ hε
      have k0 : ∀ t, 0 ≤ kk σ ε t := by
        intro t
        unfold kk
        positivity
      unfold JJ Lg
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hv'.2 (fun t _ => k0 t))]
      have s1 : ∫ t in v..1, kk σ ε t ≤ ∫ t in (0:ℝ)..1, kk σ ε t := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (ck.intervalIntegrable 0 v) (ck.intervalIntegrable v 1)]
        have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hv'.1 (fun t _ => k0 t)
        linarith
      refine s1.trans (intervalIntegral.integral_mono_on zero_le_one (ck.intervalIntegrable _ _) (inv_cont ε hε).intervalIntegrable ?_)
      intro t ht
      have ht0 := ht.1
      rw [kk_eq σ ε t ht.1]
      have hI := II_ge σ t hσ ht.1
      apply one_div_le_one_div_of_le (by positivity)
      have : (1:ℝ) ≤ bw (-σ * t) ^ 2 := one_le_pow₀ hI
      have : 0 < t + ε := by positivity
      nlinarith
    set r : ℝ → ℝ := fun v => -2 * v * ((-σ * bd (-σ * v)) * JJ σ ε v) * (ε / ((v + ε) ^ 2 * bw (-σ * v)))
    have cr : ContinuousOn r (Set.uIcc 0 1) := (Continuous.continuousOn (by fun_prop)).mul csrc
    have ch : ContinuousOn h (Set.uIcc 0 1) := fun v hv => (hh v hv).continuousAt.continuousWithinAt
    have e : ∫ v in (0:ℝ)..1, -2 * v * ff' σ ε v * (ε / ((v + ε) ^ 2 * bw (-σ * v))) =
        (∫ v in (0:ℝ)..1, 2 * ε * v / (v + ε) ^ 3 * h v) + ∫ v in (0:ℝ)..1, r v := by
      have ii1 : IntervalIntegrable (fun v => 2 * ε * v / (v + ε) ^ 3 * h v) MeasureTheory.volume 0 1 := (cG'.mul ch).intervalIntegrable
      rw [← intervalIntegral.integral_add ii1 cr.intervalIntegrable]
      apply intervalIntegral.integral_congr
      intro v hv
      have h1 := hI v hv
      have h2 := (hve v hv).ne'
      simp only [r, h, ff']
      rw [kk_eq σ ε v (hv0 v hv)]
      generalize bw (-σ * v) = W at *
      generalize JJ σ ε v = J at *
      generalize bd (-σ * v) = D at *
      field_simp
      ring
    have hL := Lg_nonneg ε hε
    have h2 : |∫ v in (0:ℝ)..1, r v| ≤ 2 * C3 * Lg ε * ε * Lg ε := by
      conv_rhs => rw [Lg.eq_1 ε]
      rw [← Lg.eq_1 ε]
      have : 2 * C3 * Lg ε * ε * Lg ε = ∫ v in (0:ℝ)..1, 2 * C3 * Lg ε * ε * (1 / (v + ε)) := by
        rw [intervalIntegral.integral_const_mul, ← Lg.eq_1 ε]
      rw [this, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ((inv_cont ε hε).const_smul (2 * C3 * Lg ε * ε)).intervalIntegrable
      filter_upwards with v hv
      have hv' : v ∈ Set.uIcc (0:ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]; exact ⟨hv.1.le, hv.2⟩
      have hvp := hv.1
      have hI := II_ge σ v hσ hvp.le
      have a1 := hC3' v hv'
      have a2 := hJ v hv'
      simp only [r]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul (-σ * bd (-σ * v)), abs_neg, abs_of_pos hvp, abs_of_pos (show 0 < ε / ((v + ε) ^ 2 * bw (-σ * v)) by positivity)]
      calc |(2:ℝ)| * v * (|-σ * bd (-σ * v)| * |JJ σ ε v|) * (ε / ((v + ε) ^ 2 * bw (-σ * v)))
          ≤ 2 * (v + ε) * (C3 * Lg ε) * (ε / ((v + ε) ^ 2 * 1)) := by
            rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
            gcongr
            linarith
        _ = _ := by field_simp
    rw [e]
    rw [h0] at d
    have t := abs_add_le ((∫ v in (0:ℝ)..1, 2 * ε * v / (v + ε) ^ 3 * h v) - 1) (∫ v in (0:ℝ)..1, r v)
    have e5 : (∫ v in (0:ℝ)..1, 2 * ε * v / (v + ε) ^ 3 * h v) + (∫ v in (0:ℝ)..1, r v) - 1 =
      ((∫ v in (0:ℝ)..1, 2 * ε * v / (v + ε) ^ 3 * h v) - 1) + (∫ v in (0:ℝ)..1, r v) := by ring
    rw [e5]
    have : 0 ≤ 2 * C3 * ε * (1 + 2 * Lg ε) := by positivity
    nlinarith
  have hA : Filter.Tendsto (fun N : ℕ => (∫ v in (0:ℝ)..1, -2 * v * ff' σ (1 / ((N:ℝ) + 1)) v * ((1 / ((N:ℝ) + 1)) / ((v + (1 / ((N:ℝ) + 1))) ^ 2 * bw (-σ * v))))) Filter.atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) main ?_
    simpa using (Lg_lim.const_mul (2 * (C1 + C2) + 2 * C3))
  have hI1 : bw (-σ) ≠ 0 := by simpa using hI 1 (by simp)
  have hB : Filter.Tendsto (fun N : ℕ => (1 / ((1 + 1 / ((N:ℝ) + 1)) * bw (-σ))) ^ 2) Filter.atTop (nhds ((1 / bw (-σ)) ^ 2)) := by
    have t1 : Filter.Tendsto (fun N : ℕ => 1 / ((N:ℝ) + 1)) Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have t2 := ((tendsto_const_nhds (x := (1:ℝ)) (f := Filter.atTop)).div ((t1.const_add 1).mul_const (bw (-σ))) (by simpa using hI1)).pow 2
    simpa using t2
  refine ((hA.sub hB).const_mul (4 / σ)).congr ?_
  intro N
  rw [← ff_norm σ _ hσ (by positivity)]
  field_simp

theorem bres (l : ℕ → ℝ) (hl0 : ∀ k, 0 < l k) (hlm : StrictMono l) (hz : ∀ k, bw (l k) = 0)
    (hall : ∀ y, 0 < y → bw y = 0 → ∃ k, l k = y) (hd : ∀ y, 0 < y → bw y = 0 → bd y ≠ 0)
    (hlim : Filter.Tendsto l Filter.atTop Filter.atTop) (σ : ℝ) (hσ : 0 < σ) :
    HasSum (fun k => 1 / (4 * l k * bd (l k) ^ 2) / (l k + σ) ^ 2) ((1 - (1 / bw (-σ)) ^ 2) / (4 * σ)) := by
  have hN : ∀ k, 0 < 4 * l k * bd (l k) ^ 2 := fun k => by
    have := hd _ (hl0 k) (hz k)
    have := hl0 k
    positivity
  set X : ℕ → ℕ → ℝ := fun N k => ∫ v in (0:ℝ)..1, ff σ (1 / ((N:ℝ) + 1)) v * bw (l k * v) with hX
  set Y : ℕ → ℝ := fun N => ∫ v in (0:ℝ)..1, ff σ (1 / ((N:ℝ) + 1)) v ^ 2 with hY
  have hε : ∀ N : ℕ, 0 < 1 / ((N:ℝ) + 1) := fun N => by positivity
  have hs : ∀ N, HasSum (fun k => X N k ^ 2 / (4 * l k * bd (l k) ^ 2)) (Y N) := by
    intro N
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by have := hN k; positivity)]
    have up := fun n => bessel_ineq l hl0 hlm hz hd (Finset.range n) _ _ (ff_deriv σ _ hσ (hε N)) (ff'_cont σ _ hσ (hε N)) (ff_one σ _)
    have lo := fun n => bcompl l hl0 hlm hz hall hd n _ _ (ff_deriv σ _ hσ (hε N)) (ff'_cont σ _ hσ (hε N)) (ff_one σ _)
    have t : Filter.Tendsto (fun n => Y N - 4 * (∫ v in (0:ℝ)..1, v * ff' σ (1 / ((N:ℝ) + 1)) v ^ 2) / l n) Filter.atTop (nhds (Y N)) := by
      have := (Filter.Tendsto.const_div_atTop hlim (4 * (∫ v in (0:ℝ)..1, v * ff' σ (1 / ((N:ℝ) + 1)) v ^ 2))).const_sub (Y N)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds (fun n => ?_) (fun n => up n)
    have := lo n
    simp only [hX, hY]
    linarith
  have hXl := fun k => Xlim σ (l k) hσ (hl0 k) (hz k)
  have hYl := Ylim σ hσ
  have hbs : Summable (fun k => (4 / (l k + σ)) ^ 2 / (4 * l k * bd (l k) ^ 2)) := by
    apply summable_of_sum_range_le (c := 4 / σ * (1 - (1 / bw (-σ)) ^ 2))
    · intro k
      have := hN k
      positivity
    · intro n
      refine le_of_tendsto_of_tendsto' (tendsto_finset_sum (Finset.range n) fun k _ => ((hXl k).pow 2).div_const (4 * l k * bd (l k) ^ 2)) hYl ?_
      intro N
      exact (hs N).summable.sum_le_tsum (Finset.range n) (fun k _ => by have := hN k; positivity) |>.trans (hs N).tsum_eq.le
  have t := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop) (f := fun N k => X N k ^ 2 / (4 * l k * bd (l k) ^ 2)) hbs
    (fun k => ((hXl k).pow 2).div_const _) (Filter.Eventually.of_forall fun N k => by
      have := hN k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := Xbd σ _ (l k) hσ (hε N) (hl0 k) (hz k)
      rw [← sq_abs (X N k)]
      gcongr)
  have e : ∀ N, ∑' k, X N k ^ 2 / (4 * l k * bd (l k) ^ 2) = Y N := fun N => (hs N).tsum_eq
  simp only [e] at t
  have e2 := tendsto_nhds_unique t hYl
  have h3 := hbs.hasSum
  rw [e2] at h3
  have h4 := h3.div_const 16
  have e3 : (fun k => 1 / (4 * l k * bd (l k) ^ 2) / (l k + σ) ^ 2) =
      fun k => (4 / (l k + σ)) ^ 2 / (4 * l k * bd (l k) ^ 2) / 16 := by
    funext k
    have := (hN k).ne'
    have : l k + σ ≠ 0 := by have := hl0 k; positivity
    generalize 4 * l k * bd (l k) ^ 2 = M at *
    field_simp
    norm_num
  have e4 : (1 - (1 / bw (-σ)) ^ 2) / (4 * σ) = 4 / σ * (1 - (1 / bw (-σ)) ^ 2) / 16 := by
    generalize (1 / bw (-σ)) ^ 2 = Z
    field_simp
    norm_num
  rw [e3, e4]
  exact h4

theorem const_sign (y1 y2 : ℝ) (h12 : y1 < y2) (hne : ∀ y, y1 < y → y < y2 → bw y ≠ 0) :
    ∃ e : ℝ, e ≠ 0 ∧ ∀ y, y1 < y → y < y2 → 0 < e * bw y := by
  have hm : (y1 + y2) / 2 ∈ Set.Ioo y1 y2 := ⟨by linarith, by linarith⟩
  refine ⟨bw ((y1 + y2) / 2), hne _ hm.1 hm.2, fun y h1 h2 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hne1 := hne _ hm.1 hm.2
  have hne2 := hne y h1 h2
  have h0 : (0:ℝ) ∈ bw '' Set.Ioo y1 y2 := by
    rcases lt_or_gt_of_ne hne1 with h | h
    · have : 0 ≤ bw y := by by_contra h3; push Not at h3; nlinarith [mul_pos_of_neg_of_neg h h3]
      exact isPreconnected_Ioo.intermediate_value hm ⟨h1, h2⟩ bw_cont.continuousOn ⟨h.le, this⟩
    · have : bw y ≤ 0 := by by_contra h3; push Not at h3; nlinarith [mul_pos h h3]
      exact isPreconnected_Ioo.intermediate_value ⟨h1, h2⟩ hm bw_cont.continuousOn ⟨this, h.le⟩
  obtain ⟨x, hx, hx0⟩ := h0
  exact hne x hx.1 hx.2 hx0

theorem end_sign (e y1 y2 : ℝ) (h12 : y1 < y2) (he : ∀ y, y1 < y → y < y2 → 0 < e * bw y) (h0 : bw y2 = 0) :
    e * bd y2 ≤ 0 := by
  have h := (bw_deriv y2).const_mul e
  rw [hasDerivAt_iff_tendsto_slope] at h
  have h2 : Filter.Tendsto (slope (fun y => e * bw y) y2) (nhdsWithin y2 (Set.Iio y2)) (nhds (e * bd y2)) :=
    h.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT h12] with y hy
  have := he y hy.1 hy.2
  simp only [slope, vsub_eq_sub, smul_eq_mul, h0, mul_zero, sub_zero]
  have h3 : (y - y2)⁻¹ ≤ 0 := inv_nonpos.2 (by linarith [hy.2])
  exact mul_nonpos_of_nonpos_of_nonneg h3 this.le

noncomputable def GG (L r r1 : ℝ → ℝ) (t1 t : ℝ) : ℝ :=
  ((r1 t / 2 * bw (L t) + L t * bd (L t)) * Real.sin (t - t1) - r t * bw (L t) * Real.cos (t - t1)) / √(r t)

theorem GG_deriv (L L' r r1 r2 : ℝ → ℝ) (t1 t : ℝ) (hL : HasDerivAt L (L' t) t) (hr : HasDerivAt r (r1 t) t)
    (hr1 : HasDerivAt r1 (r2 t) t) (h0 : 0 < r t) (hL0 : 0 < L t) (hrL : r t * L' t = L t) :
    HasDerivAt (GG L r r1 t1) ((1 - (L' t ^ 2 / (4 * L t) - r2 t / (2 * r t) + r1 t ^ 2 / (4 * r t ^ 2)))
      * √(r t) * bw (L t) * Real.sin (t - t1)) t := by
  have hw := (bw_deriv (L t)).comp t hL
  have hp := (bp_deriv (L t)).comp t hL
  have hs := (Real.hasDerivAt_sin (t - t1)).comp t ((hasDerivAt_id t).sub_const t1)
  have hc := (Real.hasDerivAt_cos (t - t1)).comp t ((hasDerivAt_id t).sub_const t1)
  have hq := hr.sqrt h0.ne'
  have hsq : 0 < √(r t) := Real.sqrt_pos.2 h0
  have H := (((((hr1.div_const 2).mul hw).add hp).mul hs).sub ((hr.mul hw).mul hc)).div hq hsq.ne'
  refine HasDerivAt.congr_deriv H ?_
  simp only [Function.comp, id, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  have e : √(r t) ^ 2 = r t := Real.sq_sqrt h0.le
  have hL' : L' t = L t / r t := by rw [eq_div_iff h0.ne']; linarith
  rw [hL']
  generalize √(r t) = q at *
  generalize Real.sin (t - t1) = S at *
  generalize Real.cos (t - t1) = c at *
  generalize bw (L t) = w at *
  generalize bd (L t) = d at *
  generalize L t = l at *
  rw [← e]
  field_simp
  ring

theorem sturm_lo (L L' r r1 r2 : ℝ → ℝ) (t1 t2 : ℝ) (h12 : t1 < t2)
    (hL : ∀ t, t1 ≤ t → HasDerivAt L (L' t) t) (hr : ∀ t, t1 ≤ t → HasDerivAt r (r1 t) t)
    (hr1 : ∀ t, t1 ≤ t → HasDerivAt r1 (r2 t) t) (h0 : ∀ t, t1 ≤ t → 0 < r t) (hL0 : ∀ t, t1 ≤ t → 0 < L t)
    (hrL : ∀ t, t1 ≤ t → r t * L' t = L t) (hmono : ∀ a b, t1 ≤ a → a < b → L a < L b)
    (hP : ∀ t, t1 ≤ t → L' t ^ 2 / (4 * L t) - r2 t / (2 * r t) + r1 t ^ 2 / (4 * r t ^ 2) ≤ 1)
    (z1 : bw (L t1) = 0) (z2 : bw (L t2) = 0) (hd : bd (L t2) ≠ 0)
    (hne : ∀ y, L t1 < y → y < L t2 → bw y ≠ 0) : Real.pi ≤ t2 - t1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he0, he⟩ := const_sign _ _ (hmono t1 t2 le_rfl h12) hne
  have hes := end_sign e _ _ (hmono t1 t2 le_rfl h12) he z2
  have hD : ∀ t, t1 ≤ t → HasDerivAt (fun t => e * GG L r r1 t1 t) _ t := fun t ht =>
    (GG_deriv L L' r r1 r2 t1 t (hL t ht) (hr t ht) (hr1 t ht) (h0 t ht) (hL0 t ht) (hrL t ht)).const_mul e
  have hm : MonotoneOn (fun t => e * GG L r r1 t1 t) (Set.Icc t1 t2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hD t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hD t ht.1.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hD t ht.1.le).deriv]
      have a1 := he (L t) (hmono _ _ le_rfl ht.1) (hmono _ _ ht.1.le ht.2)
      have a2 : 0 < Real.sin (t - t1) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      have a3 := sub_nonneg.2 (hP t ht.1.le)
      have a4 := Real.sqrt_nonneg (r t)
      have := mul_nonneg (mul_nonneg (mul_nonneg a3 a4) a1.le) a2.le
      linarith
  have h := hm (Set.left_mem_Icc.2 h12.le) (Set.right_mem_Icc.2 h12.le) h12.le
  have hs : 0 < Real.sin (t2 - t1) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hq := Real.sqrt_pos.2 (h0 t2 h12.le)
  simp only [GG, z1, z2, sub_self, Real.sin_zero, mul_zero, zero_mul, zero_div, zero_add, sub_zero] at h
  have hneg : e * bd (L t2) < 0 := lt_of_le_of_ne hes (mul_ne_zero he0 hd)
  have hl := hL0 t2 h12.le
  have e1 : e * (L t2 * bd (L t2) * Real.sin (t2 - t1) / √(r t2)) = (e * bd (L t2)) * (L t2 * Real.sin (t2 - t1) / √(r t2)) := by ring
  rw [e1] at h
  have : 0 < L t2 * Real.sin (t2 - t1) / √(r t2) := by positivity
  nlinarith [mul_neg_of_neg_of_pos hneg this]

theorem sturm_hi (L L' r r1 r2 : ℝ → ℝ) (t1 t2 : ℝ) (h12 : t1 < t2)
    (hL : ∀ t, t1 ≤ t → HasDerivAt L (L' t) t) (hr : ∀ t, t1 ≤ t → HasDerivAt r (r1 t) t)
    (hr1 : ∀ t, t1 ≤ t → HasDerivAt r1 (r2 t) t) (h0 : ∀ t, t1 ≤ t → 0 < r t) (hL0 : ∀ t, t1 ≤ t → 0 < L t)
    (hrL : ∀ t, t1 ≤ t → r t * L' t = L t) (hmono : ∀ a b, t1 ≤ a → a < b → L a < L b)
    (hP : ∀ t, t1 ≤ t → 1 ≤ L' t ^ 2 / (4 * L t) - r2 t / (2 * r t) + r1 t ^ 2 / (4 * r t ^ 2))
    (z1 : bw (L t1) = 0)
    (hne : ∀ y, L t1 < y → y < L t2 → bw y ≠ 0) : t2 - t1 ≤ Real.pi := by
  by_contra hcon
  push Not at hcon
  have hpi := Real.pi_pos
  obtain ⟨e, he0, he⟩ := const_sign _ _ (hmono t1 t2 le_rfl h12) hne
  have hD : ∀ t, t1 ≤ t → HasDerivAt (fun t => e * GG L r r1 t1 t) _ t := fun t ht =>
    (GG_deriv L L' r r1 r2 t1 t (hL t ht) (hr t ht) (hr1 t ht) (h0 t ht) (hL0 t ht) (hrL t ht)).const_mul e
  have hm : AntitoneOn (fun t => e * GG L r r1 t1 t) (Set.Icc t1 (t1 + Real.pi)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hD t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hD t ht.1.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hD t ht.1.le).deriv]
      have a1 := he (L t) (hmono _ _ le_rfl ht.1) (hmono _ _ ht.1.le (by linarith [ht.2]))
      have a2 : 0 < Real.sin (t - t1) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      have a3 := sub_nonneg.2 (hP t ht.1.le)
      have a4 := Real.sqrt_nonneg (r t)
      have := mul_nonneg (mul_nonneg (mul_nonneg a3 a4) a1.le) a2.le
      linarith
  have h := hm (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith)) (by linarith : t1 ≤ t1 + Real.pi)
  have hq := Real.sqrt_pos.2 (h0 (t1 + Real.pi) (by linarith))
  have hrr := h0 (t1 + Real.pi) (by linarith)
  have a1 := he (L (t1 + Real.pi)) (hmono _ _ le_rfl (by linarith)) (hmono _ _ (by linarith) (by linarith))
  simp only [GG, z1, sub_self, Real.sin_zero, mul_zero, zero_mul, zero_div, add_sub_cancel_left, Real.sin_pi, Real.cos_pi, mul_neg, mul_one, sub_neg_eq_add, zero_add] at h
  have : 0 < (e * bw (L (t1 + Real.pi))) * (r (t1 + Real.pi) / √(r (t1 + Real.pi))) := by positivity
  have e1 : e * (r (t1 + Real.pi) * bw (L (t1 + Real.pi)) / √(r (t1 + Real.pi))) = (e * bw (L (t1 + Real.pi))) * (r (t1 + Real.pi) / √(r (t1 + Real.pi))) := by ring
  rw [e1] at h
  linarith

theorem gap_hi (x1 x2 : ℝ) (h1 : 0 < x1) (h12 : x1 < x2) (z1 : bw (x1 ^ 2) = 0)
    (hne : ∀ y, x1 ^ 2 < y → y < x2 ^ 2 → bw y ≠ 0) : x2 - x1 ≤ Real.pi := by
  refine sturm_hi (fun t => t ^ 2) (fun t => 2 * t) (fun t => t / 2) (fun _ => 1 / 2) (fun _ => 0) x1 x2 h12
    (fun t _ => by simpa using hasDerivAt_pow 2 t) (fun t _ => (hasDerivAt_id t).div_const 2) (fun t _ => hasDerivAt_const _ _)
    (fun t ht => by have : 0 < t := by linarith
                    positivity) (fun t ht => by have : 0 < t := by linarith
                                                positivity) (fun t _ => by ring)
    (fun a b ha hab => by nlinarith) (fun t ht => ?_) z1 hne
  have : 0 < t := by linarith
  have e : (2 * t) ^ 2 / (4 * t ^ 2) - 0 / (2 * (t / 2)) + (1 / 2) ^ 2 / (4 * (t / 2) ^ 2) = 1 + 1 / (4 * t ^ 2) := by
    field_simp
    ring
  simp only [e]
  have : 0 < 1 / (4 * t ^ 2) := by positivity
  linarith

noncomputable def al (x : ℝ) : ℝ := 1 / x - 1 / (8 * x ^ 3) + 27 / (128 * x ^ 5)

noncomputable def FF (x : ℝ) : ℝ := al x * (x ^ 2 * bd (x ^ 2)) ^ 2 +
  (1 / (2 * x) - 3 / (16 * x ^ 3) + 135 / (256 * x ^ 5)) * (x ^ 2 * bd (x ^ 2)) * bw (x ^ 2) +
  (x / 4 + 3 / (32 * x) - 45 / (512 * x ^ 3) + 675 / (1024 * x ^ 5)) * bw (x ^ 2) ^ 2

theorem ipow_deriv (c : ℝ) (n : ℕ) (d x : ℝ) (hx : 0 < x) (hd : d ≠ 0) :
    HasDerivAt (fun x : ℝ => c / (d * x ^ n)) (-(c * n) / (d * x ^ (n + 1))) x := by
  refine HasDerivAt.congr_deriv ((hasDerivAt_const x c).div ((hasDerivAt_pow n x).const_mul d) (by positivity)) ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    ring

theorem FF_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt FF (-(3375 / 1024 * bw (x ^ 2) ^ 2 / x ^ 6)) x := by
  have hq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hw := (bw_deriv (x ^ 2)).comp x hq
  have hp := (bp_deriv (x ^ 2)).comp x hq
  have i := fun c n d hd => ipow_deriv c n d x hx hd
  have H := ((((i 1 1 1 (by norm_num)).sub (i 1 3 8 (by norm_num))).add (i 27 5 128 (by norm_num))).mul (hp.pow 2)).add
    ((((((i 1 1 2 (by norm_num)).sub (i 3 3 16 (by norm_num))).add (i 135 5 256 (by norm_num))).mul hp).mul hw)) |>.add
    (((((((hasDerivAt_id x).div_const 4).add (i 3 1 32 (by norm_num))).sub (i 45 3 512 (by norm_num))).add (i 675 5 1024 (by norm_num)))).mul (hw.pow 2))
  have H2 := H.congr_of_eventuallyEq (f₁ := FF) (Filter.Eventually.of_forall fun t => by
    simp only [FF, al, Function.comp, id, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, pow_one, one_mul])
  refine HasDerivAt.congr_deriv H2 ?_
  simp only [Function.comp, id, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  push_cast
  generalize bw (x ^ 2) = w at *
  generalize bd (x ^ 2) = d at *
  field_simp
  ring

theorem FF_anti (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : FF y ≤ FF x := by
  have : AntitoneOn FF (Set.Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x)
    · exact fun t ht => (FF_deriv t (lt_of_lt_of_le hx ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (FF_deriv t (lt_trans hx ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have : 0 < t := lt_trans hx ht
      rw [(FF_deriv t this).deriv]
      have : 0 ≤ 3375 / 1024 * bw (t ^ 2) ^ 2 / t ^ 6 := by positivity
      linarith
  exact this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hxy) hxy

noncomputable def La (t : ℝ) : ℝ := (48 * t ^ 4 + 204 * t ^ 2 + 41) / (48 * (t ^ 2 + 4))
noncomputable def La' (t : ℝ) : ℝ := t * (48 * t ^ 4 + 384 * t ^ 2 + 775) / (24 * (t ^ 2 + 4) ^ 2)
noncomputable def ra (t : ℝ) : ℝ := (48 * t ^ 4 + 204 * t ^ 2 + 41) * (t ^ 2 + 4) / (2 * t * (48 * t ^ 4 + 384 * t ^ 2 + 775))
noncomputable def ra1 (t : ℝ) : ℝ := (2304 * t ^ 10 + 36288 * t ^ 8 + 214656 * t ^ 6 + 552252 * t ^ 4 + 475247 * t ^ 2 - 127100) / (2 * t ^ 2 * (48 * t ^ 4 + 384 * t ^ 2 + 775) ^ 2)
noncomputable def ra2 (t : ℝ) : ℝ := 4 * (6912 * t ^ 12 + 117504 * t ^ 10 + 1211328 * t ^ 8 + 7351152 * t ^ 6 + 23377401 * t ^ 4 + 36604800 * t ^ 2 + 24625625) / (t ^ 3 * (48 * t ^ 4 + 384 * t ^ 2 + 775) ^ 3)

theorem pw (t : ℝ) (n : ℕ) (c : ℝ) : HasDerivAt (fun t : ℝ => c * t ^ n) (c * (n * t ^ (n - 1))) t :=
  (hasDerivAt_pow n t).const_mul c

theorem La_deriv (t : ℝ) : HasDerivAt La (La' t) t := by
  have h1 : t ^ 2 + 4 ≠ 0 := by positivity
  have H := (((pw t 4 48).add (pw t 2 204)).add_const 41).div (((hasDerivAt_pow 2 t).add_const 4).const_mul 48) (by positivity)
  refine HasDerivAt.congr_deriv H ?_
  simp only [La', Pi.add_apply]
  push_cast
  field_simp
  ring

theorem ra_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt ra (ra1 t) t := by
  have H := ((((pw t 4 48).add (pw t 2 204)).add_const 41).mul ((hasDerivAt_pow 2 t).add_const 4)).div
    (((hasDerivAt_id t).const_mul 2).mul (((pw t 4 48).add (pw t 2 384)).add_const 775)) (by
      simp only [Pi.mul_apply, Pi.add_apply, id]; positivity)
  refine HasDerivAt.congr_deriv H ?_
  simp only [ra1, Pi.add_apply, Pi.mul_apply, id]
  push_cast
  field_simp
  ring

theorem ra1_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt ra1 (ra2 t) t := by
  have H := ((((((pw t 10 2304).add (pw t 8 36288)).add (pw t 6 214656)).add (pw t 4 552252)).add (pw t 2 475247)).sub_const 127100).div
    ((pw t 2 2).mul ((((pw t 4 48).add (pw t 2 384)).add_const 775).pow 2)) (by
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]; positivity)
  refine HasDerivAt.congr_deriv H ?_
  simp only [ra2, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem La_pos (t : ℝ) : 0 < La t := by unfold La; positivity
theorem ra_pos (t : ℝ) (ht : 0 < t) : 0 < ra t := by unfold ra; positivity
theorem raLa (t : ℝ) (ht : 0 < t) : ra t * La' t = La t := by
  unfold ra La La'
  field_simp
  ring

theorem Pa_le (t : ℝ) (ht : 0 < t) : La' t ^ 2 / (4 * La t) - ra2 t / (2 * ra t) + ra1 t ^ 2 / (4 * ra t ^ 2) ≤ 1 := by
  have e : 1 - (La' t ^ 2 / (4 * La t) - ra2 t / (2 * ra t) + ra1 t ^ 2 / (4 * ra t ^ 2)) =
    (142000128*t^18 + 8899117056*t^16 + 166345629696*t^14 + 1535468062464*t^12 + 8180010288576*t^10 + 26543537608224*t^8 + 52291054388328*t^6 + 58551837672295*t^4 + 30300422404800*t^2 + 2326235040000)/(48*t^2*(t^2 + 4)^3*(48*t^4 + 204*t^2 + 41)^2*(48*t^4 + 384*t^2 + 775)^2) := by
    unfold ra1 ra2 ra La La'
    field_simp
    ring
  have : 0 < 1 - (La' t ^ 2 / (4 * La t) - ra2 t / (2 * ra t) + ra1 t ^ 2 / (4 * ra t ^ 2)) := by
    rw [e]; positivity
  linarith

theorem La_eq (t : ℝ) : La t = t ^ 2 + 1 / 4 - 7 / (48 * (t ^ 2 + 4)) := by
  unfold La
  field_simp
  ring

theorem La_mono (a b : ℝ) (ha : 0 < a) (hab : a < b) : La a < La b := by
  rw [La_eq, La_eq]
  have h1 : a ^ 2 < b ^ 2 := by nlinarith
  have h2 : 7 / (48 * (b ^ 2 + 4)) < 7 / (48 * (a ^ 2 + 4)) := by gcongr
  linarith

theorem La_inv (y : ℝ) (hy : 5.7 ≤ y) : ∃ t, 2.3 ≤ t ∧ La t = y := by
  have hc : ContinuousOn La (Set.Icc 2.3 y) := fun t _ => (La_deriv t).continuousAt.continuousWithinAt
  have h := intermediate_value_Icc (by linarith : (2.3:ℝ) ≤ y) hc
  have : y ∈ Set.Icc (La 2.3) (La y) := by
    constructor
    · refine le_trans ?_ hy
      unfold La
      norm_num
    · rw [La_eq]
      have : 7 / (48 * (y ^ 2 + 4)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
  obtain ⟨t, ht, h2⟩ := h this
  exact ⟨t, ht.1, h2⟩

theorem gap_lo (t1 t2 : ℝ) (h1 : 0 < t1) (h12 : t1 < t2) (z1 : bw (La t1) = 0) (z2 : bw (La t2) = 0)
    (hd : bd (La t2) ≠ 0) (hne : ∀ y, La t1 < y → y < La t2 → bw y ≠ 0) : Real.pi ≤ t2 - t1 :=
  sturm_lo La La' ra ra1 ra2 t1 t2 h12 (fun t _ => La_deriv t) (fun t ht => ra_deriv t (by linarith))
    (fun t ht => ra1_deriv t (by linarith)) (fun t ht => ra_pos t (by linarith)) (fun t _ => La_pos t)
    (fun t ht => raLa t (by linarith)) (fun a b ha hab => La_mono a b (by linarith) hab)
    (fun t ht => Pa_le t (by linarith)) z1 z2 hd hne

theorem polyE (s : ℝ) (hs : 29 ≤ s) : 0 < s * ((s ^ 2 - 11.738 * s + 192.39) + 7 / 48) ^ 2 * 128 ^ 2 * (s + 1 / 4 - 7 / (48 * (s + 4))) ^ 3 -
    (128 * (s + 1 / 4 - 7 / (48 * (s + 4))) ^ 2 - 16 * (s + 1 / 4 - 7 / (48 * (s + 4))) + 27) ^ 2 * (s ^ 2 - 11.738 * s + 192.39) ^ 2 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ s = 29 + x := ⟨s - 29, by linarith, by ring⟩
  have h : (29 + x) + 4 ≠ 0 := by positivity
  have e : (29 + x) * (((29 + x) ^ 2 - 11.738 * (29 + x) + 192.39) + 7 / 48) ^ 2 * 128 ^ 2 * ((29 + x) + 1 / 4 - 7 / (48 * ((29 + x) + 4))) ^ 3 -
    (128 * ((29 + x) + 1 / 4 - 7 / (48 * ((29 + x) + 4))) ^ 2 - 16 * ((29 + x) + 1 / 4 - 7 / (48 * ((29 + x) + 4))) + 27) ^ 2 * ((29 + x) ^ 2 - 11.738 * (29 + x) + 192.39) ^ 2
    = (11953329408000*x^9 + 2984737020952896*x^8 + 330361322144717664*x^7 + 21274287893490169620*x^6 + 878187566013605620344*x^5 + 24078807419542846628112*x^4 + 437793898874717649090240*x^3 + 5073964861944021066391874*x^2 + 33829651410245193968053078*x + 97917939429506673416983797) / (243000000 * ((29 + x) + 4) ^ 4) := by
    field_simp
    ring
  rw [e]
  positivity

/-- key gap inequality -/
theorem gap_main (t x : ℝ) (ht : 5.4 ≤ t) (hx : 0 < x) (hxt : x ^ 2 = La t) :
    4 * Real.pi * (x * (1 - 1 / (8 * x ^ 2) + 27 / (128 * x ^ 4))) < La (t + Real.pi) - La (t - Real.pi) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hs : 29 ≤ t ^ 2 := by nlinarith
  have hpi2l : 9.869 ≤ Real.pi ^ 2 := by nlinarith
  have hpi2u : Real.pi ^ 2 ≤ 9.8697 := by nlinarith
  set D := ((t + Real.pi) ^ 2 + 4) * ((t - Real.pi) ^ 2 + 4) with hD
  set U := (t ^ 2) ^ 2 - 11.738 * t ^ 2 + 192.39 with hU
  have hD0 : 0 < D := by positivity
  have hDU : D ≤ U := by
    have e : D = (t ^ 2) ^ 2 - 2 * t ^ 2 * Real.pi ^ 2 + 8 * t ^ 2 + (Real.pi ^ 2 + 4) ^ 2 := by rw [hD]; ring
    have h1 : (Real.pi ^ 2 + 4) ^ 2 ≤ 192.39 := by nlinarith
    rw [e, hU]
    nlinarith
  have hU0 : 0 < U := lt_of_lt_of_le hD0 hDU
  have e1 : La (t + Real.pi) - La (t - Real.pi) = 4 * Real.pi * (t * (1 + 7 / 48 / D)) := by
    rw [La_eq, La_eq, hD]
    field_simp
    ring
  rw [e1]
  have hpi := Real.pi_pos
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h2 : t * (1 + 7 / 48 / U) ≤ t * (1 + 7 / 48 / D) := by gcongr
  refine lt_of_lt_of_le ?_ h2
  have hp := polyE (t ^ 2) hs
  rw [← La_eq t, ← hxt] at hp
  rw [← hU] at hp
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have e2 : (t * (1 + 7 / 48 / U)) ^ 2 - (x * (1 - 1 / (8 * x ^ 2) + 27 / (128 * x ^ 4))) ^ 2 =
      (t ^ 2 * (U + 7 / 48) ^ 2 * 128 ^ 2 * (x ^ 2) ^ 3 - (128 * (x ^ 2) ^ 2 - 16 * x ^ 2 + 27) ^ 2 * U ^ 2) / (U ^ 2 * 128 ^ 2 * (x ^ 2) ^ 3) := by
    generalize U = u at *
    field_simp
    ring
  have : 0 < (t * (1 + 7 / 48 / U)) ^ 2 - (x * (1 - 1 / (8 * x ^ 2) + 27 / (128 * x ^ 4))) ^ 2 := by
    rw [e2]; positivity
  linarith

theorem gap_zero (t t' x : ℝ) (ht : 2.3 ≤ t) (hx : 0 < x) (hx2 : 5.7 ≤ x ^ 2) (hxt : x ^ 2 = La t) (htt : t + Real.pi ≤ t') :
    4 * Real.pi * (x * (1 - 1 / (8 * x ^ 2) + 27 / (128 * x ^ 4))) < La t + La t' := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h1 : La (t + Real.pi) ≤ La t' := by
    rcases htt.eq_or_lt with h | h
    · rw [h]
    · exact (La_mono _ _ (by linarith) h).le
  have h2 : La t + 2 * t * Real.pi + Real.pi ^ 2 ≤ La (t + Real.pi) := by
    rw [La_eq, La_eq]
    have : 7 / (48 * ((t + Real.pi) ^ 2 + 4)) ≤ 7 / (48 * (t ^ 2 + 4)) := by
      gcongr
      linarith
    nlinarith
  have h3 : x ^ 2 ≤ t ^ 2 + 1 / 4 := by
    rw [hxt, La_eq]
    have : 0 < 7 / (48 * (t ^ 2 + 4)) := by positivity
    linarith
  have h4 : x - 0.1 ≤ t := by nlinarith
  have h5 : x * (1 - 1 / (8 * x ^ 2) + 27 / (128 * x ^ 4)) ≤ x := by
    have : 27 / (128 * x ^ 4) ≤ 1 / (8 * x ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)]
    nlinarith
  have h6 : 4 * Real.pi * (x * (1 - 1 / (8 * x ^ 2) + 27 / (128 * x ^ 4))) ≤ 4 * Real.pi * x := by gcongr
  rw [← hxt] at h2 ⊢
  nlinarith [sq_nonneg (x - Real.pi / 2), mul_le_mul_of_nonneg_left h4 Real.pi_pos.le]

theorem amp_aux (l a : ℕ → ℝ) (hl0 : ∀ k, 0 < l k) (hlm : StrictMono l) (ha : ∀ k, 0 ≤ a k)
    (hlim : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hA : ∀ σ : ℝ, 0 < σ → ∃ A, A ≤ 1 / (4 * σ) ∧ HasSum (fun k => a k / (l k + σ) ^ 2) A)
    (ρ : ℝ) (hρ : 1 / 4 < ρ) (K : ℕ) (h : ∀ k, K ≤ k → ρ * (l (k + 1) - l k) ≤ a k) : False := by
  have hσ : 0 < (l K + 1) / (4 * ρ - 1) := div_pos (by linarith [hl0 K]) (by linarith)
  have e0 : (4 * ρ - 1) * ((l K + 1) / (4 * ρ - 1)) = l K + 1 := by
    have : 4 * ρ - 1 ≠ 0 := by linarith
    field_simp
  obtain ⟨A, hA1, hA2⟩ := hA _ hσ
  generalize (l K + 1) / (4 * ρ - 1) = σ at *
  have hp : ∀ k, 0 < l k + σ := fun k => by linarith [hl0 k]
  have ind : ∀ n, ρ * (1 / (l K + σ) - 1 / (l (K + n) + σ)) ≤ ∑ k ∈ Finset.range n, a (K + k) / (l (K + k) + σ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 := h (K + n) (by omega)
      have p := hp (K + n)
      have q := hp (K + n + 1)
      have hm : l (K + n) < l (K + n + 1) := hlm (by omega)
      have h2 : ρ * (1 / (l (K + n) + σ) - 1 / (l (K + n + 1) + σ)) ≤ a (K + n) / (l (K + n) + σ) ^ 2 := by
        have e : ρ * (1 / (l (K + n) + σ) - 1 / (l (K + n + 1) + σ)) = ρ * (l (K + n + 1) - l (K + n)) / ((l (K + n) + σ) * (l (K + n + 1) + σ)) := by
          field_simp
          ring
        rw [e]
        have h3 : 0 ≤ ρ * (l (K + n + 1) - l (K + n)) := mul_nonneg (by linarith) (by linarith)
        calc _ ≤ ρ * (l (K + n + 1) - l (K + n)) / ((l (K + n) + σ) ^ 2) := by
              apply div_le_div_of_nonneg_left h3 (by positivity)
              nlinarith
          _ ≤ _ := by gcongr
      rw [← add_assoc]
      linarith
  have up : ∀ n, ρ * (1 / (l K + σ) - 1 / (l (K + n) + σ)) ≤ A := by
    intro n
    refine (ind n).trans ?_
    have h1 := sum_le_hasSum (Finset.range (K + n)) (fun k _ => div_nonneg (ha k) (sq_nonneg _)) hA2
    rw [Finset.sum_range_add] at h1
    have h2 : 0 ≤ ∑ x ∈ Finset.range K, a x / (l x + σ) ^ 2 := Finset.sum_nonneg (fun k _ => div_nonneg (ha k) (sq_nonneg _))
    linarith
  have t1 : Filter.Tendsto (fun n => l (K + n) + σ) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_add_const_right
    refine hlim.comp ?_
    exact Filter.tendsto_atTop_mono (fun n => Nat.le_add_left n K) Filter.tendsto_id
  have t2 : Filter.Tendsto (fun n => ρ * (1 / (l K + σ) - 1 / (l (K + n) + σ))) Filter.atTop (nhds (ρ * (1 / (l K + σ) - 0))) :=
    ((t1.const_div_atTop 1).const_sub _).const_mul ρ
  have h3 := le_of_tendsto' t2 up
  have h4 := h3.trans hA1
  rw [sub_zero, mul_one_div, div_le_div_iff₀ (hp K) (by positivity)] at h4
  nlinarith

theorem toep (θ r : ℝ → ℕ → ℝ) (Θ : ℝ → ℝ) (Θ0 R : ℝ) (η : ℕ → ℝ)
    (h0 : ∀ σ, 0 < σ → ∀ i, 0 ≤ θ σ i) (hs : ∀ σ, 0 < σ → HasSum (θ σ) (Θ σ))
    (hΘ : Filter.Tendsto Θ Filter.atTop (nhds Θ0)) (hi : ∀ i, Filter.Tendsto (fun σ => θ σ i) Filter.atTop (nhds 0))
    (hr : ∀ σ, 0 < σ → ∀ i, |r σ i - R| ≤ η i) (hη : Filter.Tendsto η Filter.atTop (nhds 0)) :
    (∀ σ, 0 < σ → Summable (fun i => r σ i * θ σ i)) ∧
    Filter.Tendsto (fun σ => ∑' i, r σ i * θ σ i) Filter.atTop (nhds (R * Θ0)) := by
  have hη0 : ∀ i, 0 ≤ η i := fun i => (abs_nonneg _).trans (hr 1 one_pos i)
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, η i ≤ M := by
    obtain ⟨M, hM⟩ := hη.bddAbove_range
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  have hM0 : 0 ≤ M := (hη0 0).trans (hM 0)
  have s1 : ∀ σ, 0 < σ → Summable (fun i => (r σ i - R) * θ σ i) := by
    intro σ hσ
    refine Summable.of_norm_bounded ((hs σ hσ).summable.mul_left M) (fun i => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 σ hσ i)]
    exact mul_le_mul_of_nonneg_right ((hr σ hσ i).trans (hM i)) (h0 σ hσ i)
  have e : ∀ σ, 0 < σ → HasSum (fun i => r σ i * θ σ i) ((∑' i, (r σ i - R) * θ σ i) + R * Θ σ) := by
    intro σ hσ
    refine ((s1 σ hσ).hasSum.add ((hs σ hσ).mul_left R)).congr_fun ?_
    intro i
    ring
  refine ⟨fun σ hσ => (e σ hσ).summable, ?_⟩
  have key : Filter.Tendsto (fun σ => ∑' i, (r σ i - R) * θ σ i) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (2 * (|Θ0| + 1)) := by positivity
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hη.eventually (gt_mem_nhds hδ))
    have t1 : Filter.Tendsto (fun σ => ∑ i ∈ Finset.range K, M * θ σ i) Filter.atTop (nhds 0) := by
      have := tendsto_finset_sum (Finset.range K) (fun i _ => (hi i).const_mul M)
      simpa using this
    have t2 : ∀ᶠ σ in Filter.atTop, Θ σ < |Θ0| + 1 := hΘ.eventually (gt_mem_nhds (by linarith [le_abs_self Θ0]))
    filter_upwards [t1.eventually (gt_mem_nhds (half_pos hε)), t2, Filter.eventually_gt_atTop 0] with σ h1 h2 hσ
    rw [Real.dist_eq, sub_zero]
    have hsum : HasSum (fun i => (if i ∈ Finset.range K then M * θ σ i else 0) + ε / (2 * (|Θ0| + 1)) * θ σ i)
        ((∑ i ∈ Finset.range K, M * θ σ i) + ε / (2 * (|Θ0| + 1)) * Θ σ) :=
      by
        have h := hasSum_sum_of_ne_finset_zero (f := fun i => if i ∈ Finset.range K then M * θ σ i else 0)
          (s := Finset.range K) (L := SummationFilter.unconditional ℕ) (fun i hi => if_neg hi)
        rw [Finset.sum_congr rfl (fun i hi => if_pos hi)] at h
        exact h.add ((hs σ hσ).mul_left _)
    have b : ‖∑' i, (r σ i - R) * θ σ i‖ ≤ (∑ i ∈ Finset.range K, M * θ σ i) + ε / (2 * (|Θ0| + 1)) * Θ σ := by
      refine tsum_of_norm_bounded hsum (fun i => ?_)
      have hθ := h0 σ hσ i
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ]
      have h3 := mul_le_mul_of_nonneg_right (hr σ hσ i) hθ
      by_cases hik : i ∈ Finset.range K
      · rw [if_pos hik]
        have := mul_le_mul_of_nonneg_right (hM i) hθ
        have : 0 ≤ ε / (2 * (|Θ0| + 1)) * θ σ i := by positivity
        linarith
      · rw [if_neg hik]
        have := mul_le_mul_of_nonneg_right (hK i (by simpa using hik)).le hθ
        linarith
    rw [Real.norm_eq_abs] at b
    have c : ε / (2 * (|Θ0| + 1)) * Θ σ ≤ ε / 2 := by
      calc _ ≤ ε / (2 * (|Θ0| + 1)) * (|Θ0| + 1) := by gcongr
        _ = ε / 2 := by field_simp
    linarith
  have t := key.add (hΘ.const_mul R)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
  exact (e σ hσ).tsum_eq.symm

theorem frac_lim (c : ℝ) : Filter.Tendsto (fun σ : ℝ => σ / (c + σ)) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun σ : ℝ => c + σ) Filter.atTop Filter.atTop := Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id
  have h := (h1.const_div_atTop c).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with σ hσ
  field_simp
  ring

theorem frac_lim2 (c : ℝ) : Filter.Tendsto (fun σ : ℝ => σ / (c + σ) ^ 2) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun σ : ℝ => c + σ) Filter.atTop Filter.atTop := Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id
  have h := (frac_lim c).mul (h1.const_div_atTop 1)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with σ hσ
  field_simp

/-- telescoping HasSum -/
theorem tele (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop (nhds 0)) (h : ∀ i, f (i + 1) ≤ f i) :
    HasSum (fun i => f i - f (i + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.2 (h i))]
  have : ∀ n, ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n := fun n => Finset.sum_range_sub' f n
  simp only [this]
  simpa using hf.const_sub (f 0)

theorem final_lim (l a S E : ℕ → ℝ) (hl0 : ∀ k, 0 < l k) (hlm : StrictMono l)
    (hlim : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hS0 : S 0 = 0) (hS : ∀ i, S (i + 1) = S i + a i) (hSb : ∀ i, 0 ≤ S i ∧ S i ≤ 2 * l i)
    (hE : ∀ i, E i = 2 * S (i + 1) - (l i + l (i + 1)) / 4) (hEneg : ∀ i, E i < 0) (hEa : Antitone E)
    (hg1 : Filter.Tendsto (fun i => (l (i + 1) - l i) ^ 2 / l i) Filter.atTop (nhds (4 * Real.pi ^ 2)))
    (hg2 : Filter.Tendsto (fun i => (l (i + 1) - l i) ^ 2 / l (i + 1)) Filter.atTop (nhds (4 * Real.pi ^ 2)))
    (hA : ∀ σ : ℝ, 0 < σ → HasSum (fun k => a k / (l k + σ) ^ 2) ((1 - (1 / bw (-σ)) ^ 2) / (4 * σ))) :
    Filter.Tendsto E Filter.atTop (nhds (-(Real.pi ^ 2) / 6)) := by
  have hp : ∀ σ, 0 < σ → ∀ i, 0 < l i + σ := fun σ hσ i => by linarith [hl0 i]
  have hstep : ∀ i, l i < l (i + 1) := fun i => hlm (Nat.lt_succ_self i)
  have hpinf : ∀ σ : ℝ, Filter.Tendsto (fun i => l i + σ) Filter.atTop Filter.atTop := fun σ =>
    Filter.tendsto_atTop_add_const_right _ _ hlim
  have inv1 : ∀ σ : ℝ, Filter.Tendsto (fun i => 1 / (l i + σ)) Filter.atTop (nhds 0) := fun σ => (hpinf σ).const_div_atTop 1
  -- weights θ
  set θ : ℝ → ℕ → ℝ := fun σ i => (σ / (l i + σ)) ^ 2 - (σ / (l (i + 1) + σ)) ^ 2 with hθ
  have θ0 : ∀ σ, 0 < σ → ∀ i, 0 ≤ θ σ i := by
    intro σ hσ i
    have := hp σ hσ i
    have := hp σ hσ (i + 1)
    have := hstep i
    simp only [hθ]
    rw [sub_nonneg]
    gcongr
  have θs : ∀ σ, 0 < σ → HasSum (θ σ) ((σ / (l 0 + σ)) ^ 2) := by
    intro σ hσ
    refine tele (fun i => (σ / (l i + σ)) ^ 2) ?_ (fun i => sub_nonneg.1 (θ0 σ hσ i))
    simpa using ((hpinf σ).const_div_atTop σ).pow 2
  have θΘ : Filter.Tendsto (fun σ => (σ / (l 0 + σ)) ^ 2) Filter.atTop (nhds 1) := by
    simpa using (frac_lim (l 0)).pow 2
  have θi : ∀ i, Filter.Tendsto (fun σ => θ σ i) Filter.atTop (nhds 0) := by
    intro i
    simpa using ((frac_lim (l i)).pow 2).sub ((frac_lim (l (i + 1))).pow 2)
  -- weights D
  set g : ℝ → ℕ → ℝ := fun σ i => 1 / 2 * (σ / (l i + σ)) ^ 2 - 1 / 3 * (σ / (l i + σ)) ^ 3 with hg
  set D : ℝ → ℕ → ℝ := fun σ i => g σ i - g σ (i + 1) with hD
  set W : ℝ → ℕ → ℝ := fun σ i => 3 * (l i + σ) * (l (i + 1) + σ) * ((l i + σ) + (l (i + 1) + σ)) -
      2 * σ * ((l i + σ) ^ 2 + (l i + σ) * (l (i + 1) + σ) + (l (i + 1) + σ) ^ 2) with hW
  have W1 : ∀ σ, 0 < σ → ∀ i, 6 * l i * ((l i + σ) * (l (i + 1) + σ)) ≤ W σ i := by
    intro σ hσ i
    have h1 := hl0 i
    have h2 := hstep i
    have e : W σ i - 6 * l i * ((l i + σ) * (l (i + 1) + σ)) = (l (i + 1) - l i) * (3 * ((l i + σ) * (l (i + 1) + σ)) - 2 * σ * (l (i + 1) - l i)) := by
      simp only [hW]; ring
    have h3 : 0 ≤ 3 * ((l i + σ) * (l (i + 1) + σ)) - 2 * σ * (l (i + 1) - l i) := by nlinarith [mul_pos hσ h1, mul_pos hσ (hl0 (i+1)), mul_pos h1 (hl0 (i+1))]
    have := mul_nonneg (sub_nonneg.2 h2.le) h3
    linarith
  have W2 : ∀ σ, 0 < σ → ∀ i, W σ i ≤ 6 * l (i + 1) * ((l i + σ) * (l (i + 1) + σ)) := by
    intro σ hσ i
    have h2 := hstep i
    have p := hp σ hσ i
    have q := hp σ hσ (i + 1)
    have e : 6 * l (i + 1) * ((l i + σ) * (l (i + 1) + σ)) - W σ i = (l (i + 1) - l i) * (3 * ((l i + σ) * (l (i + 1) + σ)) + 2 * σ * (l (i + 1) - l i)) := by
      simp only [hW]; ring
    have h3 := sub_nonneg.2 h2.le
    have : 0 ≤ (l (i + 1) - l i) * (3 * ((l i + σ) * (l (i + 1) + σ)) + 2 * σ * (l (i + 1) - l i)) := by positivity
    linarith
  have W0 : ∀ σ, 0 < σ → ∀ i, 0 < W σ i := by
    intro σ hσ i
    have p := hp σ hσ i
    have q := hp σ hσ (i + 1)
    have := hl0 i
    exact lt_of_lt_of_le (by positivity) (W1 σ hσ i)
  have De : ∀ σ, 0 < σ → ∀ i, D σ i = σ ^ 2 * (l (i + 1) - l i) * W σ i / (6 * (l i + σ) ^ 3 * (l (i + 1) + σ) ^ 3) := by
    intro σ hσ i
    have p := hp σ hσ i
    have q := hp σ hσ (i + 1)
    simp only [hD, hg, hW]
    field_simp
    ring
  have D0 : ∀ σ, 0 < σ → ∀ i, 0 ≤ D σ i := by
    intro σ hσ i
    have p := hp σ hσ i
    have q := hp σ hσ (i + 1)
    have w := W0 σ hσ i
    have h3 := sub_nonneg.2 (hstep i).le
    rw [De σ hσ i]
    positivity
  have Ds : ∀ σ, 0 < σ → HasSum (D σ) (g σ 0) := by
    intro σ hσ
    refine tele (g σ) ?_ (fun i => sub_nonneg.1 (D0 σ hσ i))
    have h := (hpinf σ).const_div_atTop σ
    simpa using ((h.pow 2).const_mul (1 / 2)).sub ((h.pow 3).const_mul (1 / 3))
  have gl : ∀ i, Filter.Tendsto (fun σ => g σ i) Filter.atTop (nhds (1 / 6)) := by
    intro i
    have h := (((frac_lim (l i)).pow 2).const_mul (1 / 2)).sub (((frac_lim (l i)).pow 3).const_mul (1 / 3))
    norm_num at h ⊢
    exact h
  have Di : ∀ i, Filter.Tendsto (fun σ => D σ i) Filter.atTop (nhds 0) := by
    intro i
    simpa using (gl i).sub (gl (i + 1))
  -- ratio
  set r : ℝ → ℕ → ℝ := fun σ i => (l (i + 1) - l i) ^ 2 * (6 * ((l i + σ) * (l (i + 1) + σ))) / W σ i with hr
  have T1 := toep D r (fun σ => g σ 0) (1 / 6) (4 * Real.pi ^ 2)
    (fun i => |(l (i + 1) - l i) ^ 2 / l i - 4 * Real.pi ^ 2| + |(l (i + 1) - l i) ^ 2 / l (i + 1) - 4 * Real.pi ^ 2|)
    D0 Ds (gl 0) Di (by
      intro σ hσ i
      have p := hp σ hσ i
      have q := hp σ hσ (i + 1)
      have w := W0 σ hσ i
      have l1 := hl0 i
      have l2 := hl0 (i + 1)
      have u1 : r σ i ≤ (l (i + 1) - l i) ^ 2 / l i := by
        simp only [hr]
        rw [div_le_div_iff₀ w l1]
        have := mul_le_mul_of_nonneg_left (W1 σ hσ i) (sq_nonneg (l (i + 1) - l i))
        linarith
      have u2 : (l (i + 1) - l i) ^ 2 / l (i + 1) ≤ r σ i := by
        simp only [hr]
        rw [div_le_div_iff₀ l2 w]
        have := mul_le_mul_of_nonneg_left (W2 σ hσ i) (sq_nonneg (l (i + 1) - l i))
        linarith
      rw [abs_le]
      constructor
      · linarith [neg_abs_le ((l (i + 1) - l i) ^ 2 / l (i + 1) - 4 * Real.pi ^ 2), abs_nonneg ((l (i + 1) - l i) ^ 2 / l i - 4 * Real.pi ^ 2)]
      · linarith [le_abs_self ((l (i + 1) - l i) ^ 2 / l i - 4 * Real.pi ^ 2), abs_nonneg ((l (i + 1) - l i) ^ 2 / l (i + 1) - 4 * Real.pi ^ 2)])
    (by
      have h1 := (hg1.sub_const (4 * Real.pi ^ 2)).abs
      have h2 := (hg2.sub_const (4 * Real.pi ^ 2)).abs
      simpa using h1.add h2)
  obtain ⟨T1s, T1l⟩ := T1
  -- Abel identity
  have abel : ∀ σ, 0 < σ → ∀ n, ∑ i ∈ Finset.range n, E i * θ σ i =
      2 * σ ^ 2 * (∑ i ∈ Finset.range n, a i / (l i + σ) ^ 2) - 1 / 4 * (∑ i ∈ Finset.range n, r σ i * D σ i)
       - (σ ^ 2 * (1 / (l 0 + σ)) - σ ^ 3 / 2 * (1 / (l 0 + σ)) ^ 2) + (σ ^ 2 * (1 / (l n + σ)) - σ ^ 3 / 2 * (1 / (l n + σ)) ^ 2)
       - 2 * σ ^ 2 * (S n * (1 / (l n + σ)) ^ 2) := by
    intro σ hσ n
    induction n with
    | zero => simp [hS0]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have p := hp σ hσ n
      have q := hp σ hσ (n + 1)
      have w := (W0 σ hσ n).ne'
      have e1 : r σ n * D σ n = σ ^ 2 * (l (n + 1) - l n) ^ 3 / ((l n + σ) ^ 2 * (l (n + 1) + σ) ^ 2) := by
        rw [De σ hσ n]
        simp only [hr]
        generalize W σ n = w at *
        field_simp
      rw [e1, hE n, hS n]
      simp only [hθ]
      field_simp
      ring
  have Es : ∀ σ, 0 < σ → HasSum (fun i => E i * θ σ i)
      (2 * σ ^ 2 * ((1 - (1 / bw (-σ)) ^ 2) / (4 * σ)) - 1 / 4 * (∑' i, r σ i * D σ i)
       - (σ ^ 2 * (1 / (l 0 + σ)) - σ ^ 3 / 2 * (1 / (l 0 + σ)) ^ 2)) := by
    intro σ hσ
    have hneg : HasSum (fun i => -(E i * θ σ i)) (-(2 * σ ^ 2 * ((1 - (1 / bw (-σ)) ^ 2) / (4 * σ)) - 1 / 4 * (∑' i, r σ i * D σ i)
       - (σ ^ 2 * (1 / (l 0 + σ)) - σ ^ 3 / 2 * (1 / (l 0 + σ)) ^ 2))) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by have := mul_nonpos_of_nonpos_of_nonneg (hEneg i).le (θ0 σ hσ i); linarith)]
      simp only [Finset.sum_neg_distrib, abel σ hσ]
      apply Filter.Tendsto.neg
      have b1 := (hA σ hσ).tendsto_sum_nat
      have b2 := (T1s σ hσ).hasSum.tendsto_sum_nat
      have b3 := ((inv1 σ).const_mul (σ ^ 2)).sub (((inv1 σ).pow 2).const_mul (σ ^ 3 / 2))
      have b4 : Filter.Tendsto (fun n => S n * (1 / (l n + σ)) ^ 2) Filter.atTop (nhds 0) := by
        have b5 := (inv1 σ).const_mul 2
        rw [mul_zero] at b5
        refine squeeze_zero (fun n => mul_nonneg (hSb n).1 (sq_nonneg _)) (fun n => ?_) b5
        have p := hp σ hσ n
        have h1 := (hSb n).2
        have h2 : S n ≤ 2 * (l n + σ) := by linarith
        calc S n * (1 / (l n + σ)) ^ 2 ≤ 2 * (l n + σ) * (1 / (l n + σ)) ^ 2 := by gcongr
          _ = _ := by field_simp
      have := ((((b1.const_mul (2 * σ ^ 2)).sub (b2.const_mul (1 / 4))).sub_const (σ ^ 2 * (1 / (l 0 + σ)) - σ ^ 3 / 2 * (1 / (l 0 + σ)) ^ 2)).add b3).sub (b4.const_mul (2 * σ ^ 2))
      simpa using this
    simpa using hneg.neg
  have Elim : Filter.Tendsto (fun σ => ∑' i, E i * θ σ i) Filter.atTop (nhds (-(Real.pi ^ 2) / 6)) := by
    have c1 : Filter.Tendsto (fun σ : ℝ => σ / 2 * (1 / bw (-σ)) ^ 2) Filter.atTop (nhds 0) := by
      have := (frac_lim2 4).const_mul 8
      rw [mul_zero] at this
      refine squeeze_zero' ?_ ?_ this
      · filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
        positivity
      · filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
        have h := bw_neg_ge σ hσ.le
        have h1 : 1 / bw (-σ) ≤ 1 / (1 + σ / 4) := one_div_le_one_div_of_le (by positivity) h
        have h2 : 0 ≤ 1 / bw (-σ) := by
          have : 0 < bw (-σ) := lt_of_lt_of_le (by positivity) h
          positivity
        calc σ / 2 * (1 / bw (-σ)) ^ 2 ≤ σ / 2 * (1 / (1 + σ / 4)) ^ 2 := by gcongr
          _ = 8 * (σ / (4 + σ) ^ 2) := by field_simp; ring
    have c2 := (frac_lim2 (l 0)).const_mul (l 0 ^ 2 / 2)
    have c := (c2.sub c1).sub (T1l.const_mul (1 / 4))
    have e : l 0 ^ 2 / 2 * 0 - 0 - 1 / 4 * (4 * Real.pi ^ 2 * (1 / 6)) = -(Real.pi ^ 2) / 6 := by ring
    rw [e] at c
    refine c.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
    rw [(Es σ hσ).tsum_eq]
    have p := hp σ hσ 0
    generalize (1 / bw (-σ)) ^ 2 = Z
    field_simp
    ring
  rcases tendsto_atTop_of_antitone hEa with h | ⟨L, hL⟩
  · exfalso
    have hm : Filter.Tendsto (fun i => max (E i) (-10)) Filter.atTop (nhds (-10)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h.eventually_le_atBot (-10)] with i hi
      rw [max_eq_right hi]
    have T2 := toep θ (fun _ i => max (E i) (-10)) _ 1 (-10) (fun i => |max (E i) (-10) - (-10)|) θ0 θs θΘ θi
      (fun _ _ _ => le_rfl) (by simpa using (hm.sub_const (-10)).abs)
    have := le_of_tendsto_of_tendsto Elim T2.2 (by
      filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
      exact (Es σ hσ).summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right (le_max_left _ _) (θ0 σ hσ i)) (T2.1 σ hσ))
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  · have T2 := toep θ (fun _ i => E i) _ 1 L (fun i => |E i - L|) θ0 θs θΘ θi
      (fun _ _ _ => le_rfl) (by simpa using (hL.sub_const L).abs)
    have := tendsto_nhds_unique Elim T2.2
    rw [mul_one] at this
    rw [this]
    exact hL

theorem amp (z : ℕ → ℝ) (hz0 : ∀ k, 0 < z k) (hzm : StrictMono z) (hzz : ∀ k, bw (z k ^ 2) = 0)
    (hd : ∀ y, 0 < y → bw y = 0 → bd y ≠ 0) (hz57 : ∀ k, 5.7 ≤ z k ^ 2)
    (hzlim : Filter.Tendsto z Filter.atTop Filter.atTop) (hgap : ∀ k, z (k + 1) - z k ≤ Real.pi)
    (hA : ∀ σ : ℝ, 0 < σ → HasSum (fun k => 1 / (4 * z k ^ 2 * bd (z k ^ 2) ^ 2) / (z k ^ 2 + σ) ^ 2) ((1 - (1 / bw (-σ)) ^ 2) / (4 * σ)))
    (K : ℕ) : 1 / (4 * z K ^ 2 * bd (z K ^ 2) ^ 2) ≤ Real.pi / 2 * (z K * (1 - 1 / (8 * z K ^ 2) + 27 / (128 * z K ^ 4))) := by
  have hpi := Real.pi_pos
  have hN : ∀ k, 0 < 4 * z k ^ 2 * bd (z k ^ 2) ^ 2 := fun k => by
    have h1 := hz0 k
    have := hd _ (by positivity) (hzz k)
    positivity
  have hH : ∀ k, 0 < z k * (1 - 1 / (8 * z k ^ 2)) := by
    intro k
    have h1 := hz0 k
    have h2 := hz57 k
    have : 1 / (8 * z k ^ 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    apply mul_pos h1
    linarith
  have hH' : ∀ k, z k * (1 - 1 / (8 * z k ^ 2)) ≤ z k * (1 - 1 / (8 * z k ^ 2) + 27 / (128 * z k ^ 4)) := by
    intro k
    have h1 := hz0 k
    have : 0 < 27 / (128 * z k ^ 4) := by positivity
    gcongr
    linarith
  have hF : ∀ k, 4 * FF (z k) = z k * (1 - 1 / (8 * z k ^ 2) + 27 / (128 * z k ^ 4)) * (4 * z k ^ 2 * bd (z k ^ 2) ^ 2) := by
    intro k
    have h1 := (hz0 k).ne'
    simp only [FF, al, hzz k]
    field_simp
    ring
  have hFpos : ∀ k, 0 < FF (z k) := by
    intro k
    have := mul_pos (lt_of_lt_of_le (hH k) (hH' k)) (hN k)
    linarith [hF k]
  have ha : ∀ k, 1 / (4 * z k ^ 2 * bd (z k ^ 2) ^ 2) = z k * (1 - 1 / (8 * z k ^ 2) + 27 / (128 * z k ^ 4)) / (4 * FF (z k)) := by
    intro k
    rw [hF k]
    have h1 := (hN k).ne'
    have h2 := (lt_of_lt_of_le (hH k) (hH' k)).ne'
    generalize 4 * z k ^ 2 * bd (z k ^ 2) ^ 2 = N at *
    generalize z k * (1 - 1 / (8 * z k ^ 2) + 27 / (128 * z k ^ 4)) = M at *
    field_simp
  have key : 1 / (4 * FF (z K)) ≤ Real.pi / 2 := by
    by_contra hcon
    push Not at hcon
    have hf := hFpos K
    set c := 1 / (4 * FF (z K)) with hc
    have hc0 : 0 < c := by positivity
    set ρ := (1 / 4 + c / (2 * Real.pi)) / 2 with hρ
    have h1 : 1 / 4 < c / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have h2 : 2 * Real.pi * ρ < c := by
      have : 2 * Real.pi * (c / (2 * Real.pi)) = c := by field_simp
      have h3 : 2 * Real.pi * ρ = (2 * Real.pi * (1 / 4) + 2 * Real.pi * (c / (2 * Real.pi))) / 2 := by rw [hρ]; ring
      rw [h3, this]
      linarith
    have hρ0 : 1 / 4 < ρ := by rw [hρ]; linarith
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 (hzlim.eventually_ge_atTop ((ρ * Real.pi ^ 2 + c) / (c - 2 * Real.pi * ρ)))
    refine amp_aux (fun k => z k ^ 2) (fun k => 1 / (4 * z k ^ 2 * bd (z k ^ 2) ^ 2)) (fun k => by have := hz0 k; positivity)
      (fun i j h => pow_lt_pow_left₀ (hzm h) (hz0 i).le two_ne_zero) (fun k => (one_div_pos.2 (hN k)).le)
      ((Filter.tendsto_pow_atTop two_ne_zero).comp hzlim) ?_ ρ hρ0 (max K K1) ?_
    · intro σ hσ
      refine ⟨_, ?_, hA σ hσ⟩
      gcongr
      have := sq_nonneg (1 / bw (-σ))
      linarith
    · intro k hk
      have hkK : K ≤ k := (le_max_left _ _).trans hk
      have hkK1 := hK1 k ((le_max_right _ _).trans hk)
      rw [div_le_iff₀ (by linarith)] at hkK1
      have z0 := hz0 k
      have g := hgap k
      have g0 : 0 < z (k + 1) - z k := sub_pos.2 (hzm (Nat.lt_succ_self k))
      try simp only
      rw [ha k]
      have f1 := FF_anti (z K) (z k) (hz0 K) (hzm.monotone hkK)
      have f2 := hFpos k
      have a1 : c ≤ 1 / (4 * FF (z k)) := by
        rw [hc]
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      have a2 : z k * (1 - 1 / (8 * z k ^ 2)) * c ≤ z k * (1 - 1 / (8 * z k ^ 2) + 27 / (128 * z k ^ 4)) / (4 * FF (z k)) := by
        rw [div_eq_mul_one_div _ (4 * FF (z k))]
        exact mul_le_mul (hH' k) a1 hc0.le (lt_of_lt_of_le (hH k) (hH' k)).le
      refine le_trans ?_ a2
      have a3 : z k - 1 ≤ z k * (1 - 1 / (8 * z k ^ 2)) := by
        have e : z k * (1 - 1 / (8 * z k ^ 2)) = z k - 1 / (8 * z k) := by field_simp
        rw [e]
        have h57 := hz57 k
        have : 1 / (8 * z k) ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        linarith
      have a4 := mul_le_mul_of_nonneg_right a3 hc0.le
      refine le_trans ?_ a4
      have a5 : z (k + 1) ^ 2 - z k ^ 2 ≤ Real.pi * (2 * z k + Real.pi) := by
        have : z (k + 1) ^ 2 - z k ^ 2 = (z (k + 1) - z k) * (2 * z k + (z (k + 1) - z k)) := by ring
        rw [this]
        gcongr
      have a6 : ρ * (z (k + 1) ^ 2 - z k ^ 2) ≤ ρ * (Real.pi * (2 * z k + Real.pi)) := mul_le_mul_of_nonneg_left a5 (by linarith)
      nlinarith
  rw [ha K, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right key (lt_of_lt_of_le (hH K) (hH' K)).le

theorem main_aux (z : ℕ → ℝ) (hz : Prove2MeBesselWeightLimits.PositiveZeros z) :
    (∀ i, Prove2MeBesselWeightLimits.E z i < 0) ∧ StrictAnti (Prove2MeBesselWeightLimits.E z) ∧
    Filter.Tendsto (Prove2MeBesselWeightLimits.E z) Filter.atTop (nhds (-(Real.pi^2)/6)) := by
  obtain ⟨hzm, hz1, hz2⟩ := hz
  have hpi := Real.pi_pos
  have hz0 : ∀ k, 0 < z k := fun k => (hz1 k).1
  have hzz : ∀ k, bw (z k ^ 2) = 0 := fun k => by rw [← J0_eq]; exact (hz1 k).2.1
  have hall : ∀ y, 0 < y → bw y = 0 → ∃ k, z k ^ 2 = y := by
    intro y hy h
    obtain ⟨n, hn⟩ := hz2 (√y) (Real.sqrt_pos.2 hy) (by rw [J0_eq, Real.sq_sqrt hy.le, h])
    exact ⟨n, by rw [hn, Real.sq_sqrt hy.le]⟩
  have hd : ∀ y, 0 < y → bw y = 0 → bd y ≠ 0 := by
    intro y hy h
    obtain ⟨n, hn⟩ := hall y hy h
    have h1 := (hz1 n).2.2
    rw [J1_eq, hn] at h1
    exact right_ne_zero_of_mul h1
  have hl0 : ∀ k, 0 < z k ^ 2 := fun k => by have := hz0 k; positivity
  have hlm : StrictMono (fun k => z k ^ 2) := fun i j h => by
    have := hzm h
    have := hz0 i
    try simp only
    gcongr
  have hne : ∀ k y, z k ^ 2 < y → y < z (k + 1) ^ 2 → bw y ≠ 0 := by
    intro k y h1 h2 h
    obtain ⟨j, hj⟩ := hall y ((hl0 k).trans h1) h
    rw [← hj] at h1 h2
    have := hlm.lt_iff_lt.1 h1
    have := hlm.lt_iff_lt.1 h2
    omega
  have h57 : ∀ k, 5.7 ≤ z k ^ 2 := by
    intro k
    by_contra h
    push Not at h
    exact (bw_pos _ (hl0 k).le h.le).ne' (hzz k)
  have hgap := fun k => gap_hi (z k) (z (k + 1)) (hz0 k) (hzm (Nat.lt_succ_self k)) (hzz k) (hne k)
  choose t ht1 ht2 using fun k => La_inv (z k ^ 2) (h57 k)
  have ht0 : ∀ k, 0 < t k := fun k => by linarith [ht1 k]
  have htm : ∀ k, t k < t (k + 1) := by
    intro k
    by_contra h
    push Not at h
    have h1 : z k ^ 2 < z (k + 1) ^ 2 := hlm (Nat.lt_succ_self k)
    rcases h.eq_or_lt with h | h
    · rw [← ht2 k, ← ht2 (k + 1), h] at h1
      exact lt_irrefl _ h1
    · have := La_mono _ _ (ht0 _) h
      rw [ht2, ht2] at this
      linarith
  have htg : ∀ k, Real.pi ≤ t (k + 1) - t k := by
    intro k
    apply gap_lo (t k) (t (k + 1)) (ht0 k) (htm k) <;> simp only [ht2]
    · exact hzz k
    · exact hzz (k + 1)
    · exact hd _ (hl0 _) (hzz _)
    · exact hne k
  have ht3 : ∀ k : ℕ, (k : ℝ) ≤ t k := by
    intro k
    induction k with
    | zero => simpa using (ht0 0).le
    | succ k ih =>
      push_cast
      linarith [htg k, Real.pi_gt_three]
  have htlim : Filter.Tendsto t Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono ht3 tendsto_natCast_atTop_atTop
  have htz : ∀ k, t k ≤ z k := by
    intro k
    apply le_of_sq_le_sq _ (hz0 k).le
    rw [← ht2 k, La_eq]
    have : 7 / (48 * (t k ^ 2 + 4)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (t k)]
    linarith
  have hzt : ∀ k, z k ≤ t k + 1 / (8 * t k) := by
    intro k
    have h0 := ht0 k
    apply le_of_sq_le_sq _ (by positivity)
    have e : (t k + 1 / (8 * t k)) ^ 2 = t k ^ 2 + 1 / 4 + (1 / (8 * t k)) ^ 2 := by field_simp; ring
    rw [e, ← ht2 k, La_eq]
    have : 0 < 7 / (48 * (t k ^ 2 + 4)) := by positivity
    nlinarith [sq_nonneg (1 / (8 * t k))]
  have hzlim : Filter.Tendsto z Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono htz htlim
  have hgap2 : ∀ k, Real.pi - 1 / (8 * t k) ≤ z (k + 1) - z k := by
    intro k
    linarith [htg k, htz (k + 1), hzt k]
  have hllim : Filter.Tendsto (fun k => z k ^ 2) Filter.atTop Filter.atTop := (Filter.tendsto_pow_atTop two_ne_zero).comp hzlim
  have hA := fun σ hσ => bres (fun k => z k ^ 2) hl0 hlm hzz hall hd hllim σ hσ
  have hamp := amp z hz0 hzm hzz hd h57 hzlim hgap hA
  have haeq : ∀ k, Prove2MeBesselWeightLimits.a z k = 1 / (4 * z k ^ 2 * bd (z k ^ 2) ^ 2) := by
    intro k
    unfold Prove2MeBesselWeightLimits.a
    rw [J1_eq, inv_pow, one_div]
    congr 1
    ring
  have hE : ∀ i, Prove2MeBesselWeightLimits.E z i = 2 * Prove2MeBesselWeightLimits.S z (i + 1) - (z i ^ 2 + z (i + 1) ^ 2) / 4 := fun i => rfl
  have hS0 : Prove2MeBesselWeightLimits.S z 0 = 0 := by simp [Prove2MeBesselWeightLimits.S]
  have hS : ∀ i, Prove2MeBesselWeightLimits.S z (i + 1) = Prove2MeBesselWeightLimits.S z i + Prove2MeBesselWeightLimits.a z i := by
    intro i
    simp [Prove2MeBesselWeightLimits.S, Finset.sum_range_succ]
  have hstep : ∀ i, Prove2MeBesselWeightLimits.E z (i + 1) < Prove2MeBesselWeightLimits.E z i := by
    intro i
    rw [hE, hE, hS (i + 1), haeq]
    have h1 := hamp (i + 1)
    have g1 := htg i
    have g2 := htg (i + 1)
    have h2 := gap_main (t (i + 1)) (z (i + 1)) (by linarith [ht1 i, Real.pi_gt_d4]) (hz0 _) (ht2 _).symm
    have h3 : La (t (i + 1) + Real.pi) ≤ z (i + 1 + 1) ^ 2 := by
      rw [← ht2 (i + 1 + 1)]
      rcases (show t (i + 1) + Real.pi ≤ t (i + 1 + 1) by linarith).eq_or_lt with h | h
      · rw [h]
      · exact (La_mono _ _ (by linarith [ht0 (i + 1)]) h).le
    have h4 : z i ^ 2 ≤ La (t (i + 1) - Real.pi) := by
      rw [← ht2 i]
      rcases (show t i ≤ t (i + 1) - Real.pi by linarith).eq_or_lt with h | h
      · rw [← h]
      · exact (La_mono _ _ (ht0 i) h).le
    linarith
  have hanti : StrictAnti (Prove2MeBesselWeightLimits.E z) := strictAnti_nat_of_succ_lt hstep
  have hE0 : Prove2MeBesselWeightLimits.E z 0 < 0 := by
    rw [hE, hS, hS0, haeq]
    have h1 := hamp 0
    have h2 := gap_zero (t 0) (t 1) (z 0) (ht1 0) (hz0 0) (h57 0) (ht2 0).symm (by have := htg 0; simp only [zero_add] at this; linarith)
    rw [ht2, ht2] at h2
    simp only [zero_add]
    linarith
  have hEneg : ∀ i, Prove2MeBesselWeightLimits.E z i < 0 := fun i => lt_of_le_of_lt (hanti.antitone (Nat.zero_le i)) hE0
  refine ⟨hEneg, hanti, ?_⟩
  -- gap limit
  have gl : Filter.Tendsto (fun k => z (k + 1) - z k) Filter.atTop (nhds Real.pi) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hgap2 hgap
    have h1 : Filter.Tendsto (fun k => 8 * t k) Filter.atTop Filter.atTop := htlim.const_mul_atTop (by norm_num)
    simpa using (h1.const_div_atTop 1).const_sub Real.pi
  have rl : Filter.Tendsto (fun k => (z (k + 1) - z k) / z k) Filter.atTop (nhds 0) := gl.div_atTop hzlim
  have rl2 : Filter.Tendsto (fun k => (z (k + 1) - z k) / z (k + 1)) Filter.atTop (nhds 0) :=
    gl.div_atTop (hzlim.comp (Filter.tendsto_add_atTop_nat 1))
  apply final_lim (fun k => z k ^ 2) (Prove2MeBesselWeightLimits.a z) (Prove2MeBesselWeightLimits.S z) _ hl0 hlm hllim hS0 hS ?_ hE hEneg hanti.antitone ?_ ?_ ?_
  · intro i
    have hapos : ∀ k, 0 ≤ Prove2MeBesselWeightLimits.a z k := fun k => sq_nonneg _
    refine ⟨Finset.sum_nonneg fun k _ => hapos k, ?_⟩
    induction i with
    | zero => rw [hS0]; have := hl0 0; linarith
    | succ i ih =>
      rw [hS]
      have h1 := hamp i
      rw [← haeq] at h1
      have h0 := hz0 i
      have h5 := h57 i
      have h6 : z i * (1 - 1 / (8 * z i ^ 2) + 27 / (128 * z i ^ 4)) ≤ z i := by
        have : 27 / (128 * z i ^ 4) ≤ 1 / (8 * z i ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (z i))]
        nlinarith
      have h7 : Real.pi / 2 * (z i * (1 - 1 / (8 * z i ^ 2) + 27 / (128 * z i ^ 4))) ≤ 2 * z i := by
        calc _ ≤ Real.pi / 2 * z i := by gcongr
          _ ≤ _ := by nlinarith [Real.pi_lt_d2]
      have h8 : z i + 1 ≤ z (i + 1) := by
        have := hgap2 i
        have h9 : 1 / (8 * t i) ≤ 1 := by
          rw [div_le_one (by have := ht0 i; positivity)]
          linarith [ht1 i]
        linarith [Real.pi_gt_three]
      nlinarith
  · have h := (gl.pow 2).mul ((rl.const_add 2).pow 2)
    have e : Real.pi ^ 2 * (2 + 0) ^ 2 = 4 * Real.pi ^ 2 := by ring
    rw [e] at h
    refine h.congr fun k => ?_
    have := (hz0 k).ne'
    field_simp
    ring
  · have h := (gl.pow 2).mul ((rl2.const_sub 2).pow 2)
    have e : Real.pi ^ 2 * (2 - 0) ^ 2 = 4 * Real.pi ^ 2 := by ring
    rw [e] at h
    refine h.congr fun k => ?_
    have := (hz0 (k + 1)).ne'
    field_simp
    ring
  · intro σ hσ
    simp only [haeq]
    exact hA σ hσ

end Prove2MeBesselWeightLimits.Proof_e_negative_decreasing

open Prove2MeBesselWeightLimits.Proof_e_negative_decreasing

theorem Prove2MeBesselWeightLimits.e_negative_decreasing (z : ℕ → ℝ) (hz : PositiveZeros z) :
    (∀ i, E z i < 0) ∧ StrictAnti (E z) ∧
    Filter.Tendsto (E z) Filter.atTop (nhds (-(Real.pi^2)/6)) := main_aux z hz
