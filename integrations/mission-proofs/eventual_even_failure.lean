-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLopezPousoSeguraNodes.Proof_eventual_even_failure.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLopezPousoSeguraNodes

open Prove2MeLopezPousoSeguraNodes

open scoped BigOperators

namespace Prove2MeLopezPousoSeguraNodes.Proof_eventual_even_failure

open Polynomial in
theorem leg_ode (n : ℕ) : (X^2-1) * derivative (derivative (legendre n)) + 2*X*derivative (legendre n) - C ((n:ℝ)*(n+1)) * legendre n = 0 := by
  have h0 : (X^2-1 : ℝ[X]) * derivative ((X^2-1)^n) = C (2*(n:ℝ)) * X * (X^2-1)^n := by
    rcases n with _ | n
    · simp
    · rw [derivative_pow]
      simp only [derivative_sub, derivative_X_pow, derivative_one, map_mul, Nat.add_sub_cancel]
      push_cast
      simp only [map_add, map_natCast, map_one, map_ofNat]
      ring
  have h : ∀ k : ℕ, (X^2-1 : ℝ[X]) * derivative^[k+2] ((X^2-1)^n) + C (2*(k:ℝ)+2-2*n) * X * derivative^[k+1] ((X^2-1)^n) + C (((k:ℝ)+1)*(k-2*n)) * derivative^[k] ((X^2-1)^n) = 0 := by
    intro k
    induction k with
    | zero =>
      have h1 := congrArg derivative h0
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at *
      simp only [derivative_mul, derivative_C, derivative_sub, derivative_X_pow, derivative_one, derivative_X] at h1
      simp only [map_add, map_sub, map_mul, map_natCast, map_one, map_ofNat, Nat.cast_zero, map_zero] at *
      push_cast at h1
      simp at h1 ⊢
      linear_combination h1
    | succ k ih =>
      have h1 := congrArg derivative ih
      simp only [Function.iterate_succ_apply', derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X_pow, derivative_one, derivative_X, derivative_zero] at *
      simp only [map_add, map_sub, map_mul, map_natCast, map_one, map_ofNat] at *
      push_cast at *
      simp at h1 ⊢
      linear_combination h1
  have h2 := h n
  unfold legendre
  simp only [Function.iterate_succ_apply', derivative_C_mul] at *
  have e1 : C (2*(n:ℝ)+2-2*n) = (2:ℝ[X]) := by rw [show 2*(n:ℝ)+2-2*n = 2 by ring]; rfl
  have e2 : C (((n:ℝ)+1)*(n-2*n)) = -C ((n:ℝ)*(n+1)) := by rw [← C_neg]; congr 1; ring
  rw [e1, e2] at h2
  linear_combination (C (1/((2:ℝ)^n*(n.factorial : ℝ)))) * h2

open Polynomial in
theorem leg_one (n : ℕ) : (legendre n).eval 1 = 1 := by
  unfold legendre
  have h : (derivative^[n] ((X^2-1 : ℝ[X])^n)).eval 1 = n.factorial * 2^n := by
    have h0 : ∀ p : ℝ[X], derivative^[n] p = (n.factorial : ℝ[X]) * hasseDeriv n p := by
      intro p
      rw [← factorial_smul_hasseDeriv]; simp [nsmul_eq_mul]
    rw [h0, eval_mul, eval_natCast]
    congr 1
    rw [← taylor_coeff]
    have : taylor (1:ℝ) ((X^2-1)^n) = X^n * (X+2)^n := by
      rw [taylor_apply, ← mul_pow]
      simp
      congr 1
      ring
    rw [this]
    have := coeff_X_pow_mul ((X+2 : ℝ[X])^n) n 0
    rw [zero_add] at this
    rw [this, coeff_zero_eq_eval_zero]
    simp
  rw [eval_mul, eval_C, h]
  have := Nat.factorial_pos n
  field_simp

open Polynomial in
theorem leg_neg (m : ℕ) : (legendre (2*m)).comp (-X) = legendre (2*m) := by
  have h : ∀ (k : ℕ) (p : ℝ[X]), (derivative^[k] p).comp (-X) = (-1)^k * derivative^[k] (p.comp (-X)) := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply, derivative_comp]
      simp [pow_succ]
  unfold legendre
  rw [mul_comp, C_comp, h]
  simp [pow_mul]

open Polynomial in
theorem leg_zero (m : ℕ) : (legendre (2*m)).eval 0 ^ 2 = ((m.centralBinom : ℝ)/4^m)^2 := by
  unfold legendre
  have h : (derivative^[2*m] ((X^2-1 : ℝ[X])^(2*m))).eval 0 = (2*m).factorial * ((-1)^m * m.centralBinom) := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    have : ((X^2-1 : ℝ[X])^(2*m)).coeff (0+2*m) = (-1)^m * m.centralBinom := by
      have e : ((X^2-1 : ℝ[X])^(2*m)) = expand ℝ 2 ((X + C (-1))^(2*m)) := by
        simp [sub_eq_add_neg]
      rw [e, zero_add, mul_comm 2 m, coeff_expand_mul (by norm_num), coeff_X_add_C_pow, Nat.centralBinom, mul_comm m 2]
      congr 2
      omega
    rw [this]
    simp [Nat.descFactorial_self]
  rw [eval_mul, eval_C, h]
  have := Nat.factorial_pos (2*m)
  have e : (2:ℝ)^(2*m) = 4^m := by rw [pow_mul]; norm_num
  rw [e]
  have h1 : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp
  rw [h1]; ring

open Polynomial in
theorem leg_deg (n : ℕ) : (legendre n).natDegree ≤ n := by
  unfold legendre
  refine (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans ?_)
  have : ((X^2-1 : ℝ[X])^n).natDegree ≤ n*2 := by
    refine natDegree_pow_le_of_le n ?_
    compute_degree
  omega

open Polynomial in
theorem leg_card (n : ℕ) : n ≤ Multiset.card (legendre n).roots := by
  unfold legendre
  rw [roots_C_mul _ (by positivity)]
  have h : ∀ (k : ℕ) (p : ℝ[X]), Multiset.card p.roots ≤ Multiset.card (derivative^[k] p).roots + k := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      have h1 := card_roots_le_derivative p
      have h2 := ih (derivative p)
      rw [Function.iterate_succ_apply]
      omega
  have h1 := h n ((X^2-1)^n)
  have h2 : Multiset.card ((X^2-1 : ℝ[X])^n).roots = 2*n := by
    have e : (X^2-1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by simp; ring
    rw [e, roots_pow, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
    simp
    ring
  omega

theorem tan_lb {t : ℝ} (h0 : 0 ≤ t) (h1 : t < Real.pi/2) : t + t^3/3 + 2*t^5/15 ≤ Real.tan t := by
  have key : ∀ (f f' : ℝ → ℝ), f 0 = 0 → (∀ s, HasDerivAt f (f' s) s) → (∀ s, 0 ≤ s → s < Real.pi/2 → f' s ≤ 1 + Real.tan s^2) → ∀ s, 0 ≤ s → s < Real.pi/2 → f s ≤ Real.tan s := by
    intro f f' hf hd hb s hs hs1
    have hc : ∀ x ∈ Set.Icc 0 s, Real.cos x ≠ 0 := fun x hx =>
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩).ne'
    have hdd : ∀ x ∈ Set.Icc 0 s, HasDerivAt (fun x => Real.tan x - f x) (1/Real.cos x^2 - f' x) x := fun x hx =>
      (Real.hasDerivAt_tan (hc x hx)).sub (hd x)
    have : MonotoneOn (fun x => Real.tan x - f x) (Set.Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hdd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hdd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx' : x ∈ Set.Icc 0 s := ⟨hx.1.le, hx.2.le⟩
        rw [(hdd x hx').deriv]
        have := hb x hx'.1 (by linarith [hx.2])
        have e : 1/Real.cos x^2 = 1 + Real.tan x^2 := by
          rw [Real.tan_eq_sin_div_cos]
          have := hc x hx'
          field_simp
          linarith [Real.sin_sq_add_cos_sq x]
        rw [e]; linarith
    have := this ⟨le_refl 0, hs⟩ ⟨hs, le_refl s⟩ hs
    simp [hf] at this
    linarith
  have t1 : ∀ s, 0 ≤ s → s < Real.pi/2 → s ≤ Real.tan s := fun s a b => Real.le_tan a b
  have t2 := key (fun s => s + s^3/3) (fun s => 1 + s^2) (by simp) (fun s => by
      have : HasDerivAt (fun s : ℝ => s + s^3/3) _ s := (hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 3)
      exact this.congr_deriv (by push_cast; ring)) (fun s a b => by have := t1 s a b; gcongr)
  refine key (fun s => s + s^3/3 + 2*s^5/15) (fun s => 1 + s^2 + 2*s^4/3) (by simp) (fun s => by
      have : HasDerivAt (fun s : ℝ => s + s^3/3 + 2*s^5/15) _ s := ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 3)).add (((hasDerivAt_pow 5 s).const_mul 2).div_const 15)
      exact this.congr_deriv (by push_cast; ring)) (fun s a b => ?_) t h0 h1
  have h : s + s^3/3 ≤ Real.tan s := t2 s a b
  have h3 : (s+s^3/3)^2 ≤ Real.tan s^2 := by gcongr
  nlinarith [pow_nonneg a 6]

theorem wallis_lb (m : ℕ) : 2/(Real.pi*((2*m:ℝ)+1/2)) * (1 - 1/(8*((2*m:ℝ)+1/2)^2)) ≤ ((m.centralBinom : ℝ)/4^m)^2 := by
  set c : ℕ → ℝ := fun m => ((m.centralBinom : ℝ)/4^m)^2 with hc
  set g : ℕ → ℝ := fun m => 1/((2*m:ℝ)+1/2) * (1 - 1/(8*((2*m:ℝ)+1/2)^2)) with hg
  have gpos : ∀ m, 0 < g m := by
    intro m
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : 1/(8*((2*m:ℝ)+1/2)^2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have : 0 < 1 - 1/(8*((2*m:ℝ)+1/2)^2) := by linarith
    simp only [hg]; positivity
  have cs : ∀ m : ℕ, c (m+1) = c m * ((2*m+1)/(2*m+2))^2 := by
    intro m
    have h := Nat.succ_mul_centralBinom_succ m
    have h' : ((m:ℝ)+1) * ((m+1).centralBinom : ℝ) = 2*(2*m+1)*m.centralBinom := by exact_mod_cast h
    have h2 : ((m+1).centralBinom : ℝ) = 2*(2*m+1)*m.centralBinom/(m+1) := by
      rw [eq_div_iff (by positivity)]; linarith
    simp only [hc]
    rw [h2, pow_succ]; field_simp; ring
  have W : ∀ m : ℕ, Real.Wallis.W m * (c m * (2*m+1)) = 1 := by
    intro m
    induction m with
    | zero => simp [Real.Wallis.W, hc]
    | succ m ih =>
      rw [cs]
      unfold Real.Wallis.W at *
      rw [Finset.prod_range_succ]
      refine Eq.trans ?_ ih
      generalize (∏ i ∈ Finset.range m, (2 * (i:ℝ) + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))) = P
      push_cast
      field_simp
      ring
  have hW : Filter.Tendsto (fun m => c m * (2*m+1)) Filter.atTop (nhds (2/Real.pi)) := by
    have := Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
    rw [inv_div] at this
    refine this.congr (fun m => ?_)
    exact inv_eq_of_mul_eq_one_right (W m)
  have hG : Filter.Tendsto (fun m : ℕ => (g m) * (2*m+1)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun m : ℕ => 1/((2*m:ℝ)+1/2)) Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.div_atTop tendsto_const_nhds ?_
      exact Filter.tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h2 : Filter.Tendsto (fun m : ℕ => (1 + 1/2*(1/((2*m:ℝ)+1/2))) * (1 - 1/8*(1/((2*m:ℝ)+1/2))^2)) Filter.atTop (nhds ((1+1/2*0)*(1-1/8*0^2))) :=
      ((h1.const_mul _).const_add _).mul (((h1.pow 2).const_mul _).const_sub _)
    norm_num at h2
    refine Filter.Tendsto.congr (fun m => ?_) (by norm_num; exact h2)
    simp only [hg]
    field_simp
    ring
  have hR : Filter.Tendsto (fun m => c m / g m) Filter.atTop (nhds (2/Real.pi)) := by
    have := hW.div hG one_ne_zero
    rw [div_one] at this
    refine this.congr (fun m => ?_)
    have := gpos m
    simp only [Pi.div_apply]
    field_simp
  have hA : Antitone (fun m => c m / g m) := by
    refine antitone_nat_of_succ_le (fun m => ?_)
    rw [div_le_div_iff₀ (gpos _) (gpos _), cs]
    have h0 : 0 ≤ c m := by simp only [hc]; positivity
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    simp only [hg]
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    rw [← sub_nonneg]
    have : 1/((2*((m:ℝ)+1))+1/2) * (1 - 1/(8*((2*((m:ℝ)+1))+1/2)^2)) - ((2*m+1)/(2*m+2))^2 * (1/((2*m:ℝ)+1/2) * (1 - 1/(8*((2*m:ℝ)+1/2)^2))) = 2*(11*((2*m:ℝ)+1/2)^2+22*((2*m:ℝ)+1/2)+4)/(8*((2*m:ℝ)+1/2)^3*((2*m:ℝ)+1/2+2)^3*(2*((2*m:ℝ)+1/2)+3)^2) := by
      field_simp
      ring
    rw [this]
    positivity
  have := hA.le_of_tendsto hR m
  rw [le_div_iff₀ (gpos m)] at this
  refine le_trans (le_of_eq ?_) this
  simp only [hg]
  have := Real.pi_pos
  field_simp

open Polynomial in
noncomputable def II : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (-1:ℝ)..1, p.eval x
  map_add' p q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)
  map_smul' c p := by
    simp only [eval_smul, RingHom.id_apply, smul_eq_mul]
    exact intervalIntegral.integral_const_mul _ _

open Polynomial in
theorem II_deriv (p : ℝ[X]) : II (derivative p) = p.eval 1 - p.eval (-1) := by
  show ∫ x in (-1:ℝ)..1, (derivative p).eval x = _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x) ((derivative p).continuous.intervalIntegrable _ _)

open Polynomial in
theorem II_pos (w p : ℝ[X]) (hp : p ≠ 0) (hw : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ w.eval x) (hw' : ∀ x ∈ Set.Ioo (-1:ℝ) 1, 0 < w.eval x) : 0 < II (w*p^2) := by
  show 0 < ∫ x in (-1:ℝ)..1, (w*p^2).eval x
  refine intervalIntegral.integral_pos (by norm_num) (w*p^2).continuous.continuousOn (fun x hx => ?_) ?_
  · rw [eval_mul, eval_pow]
    exact mul_nonneg (hw x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)
  · have h : (Set.Ioo (-1:ℝ) 1 \ (p.roots.toFinset : Set ℝ)).Nonempty :=
      ((Set.Ioo_infinite (by norm_num)).sdiff (Finset.finite_toSet _)).nonempty
    obtain ⟨c, hc, hc2⟩ := h
    refine ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
    have : p.eval c ≠ 0 := by
      intro h0
      apply hc2
      simp [hp, h0]
    rw [eval_mul, eval_pow]
    have := hw' c hc
    positivity

open Polynomial in
theorem orth (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < n) : II (legendre n * q) = 0 := by
  have c2 : C (2:ℝ) = 2 := rfl
  have h1 : ∀ q : ℝ[X], II (legendre n * (C ((n:ℝ)*(n+1)) * q + derivative ((1-X^2) * derivative q))) = 0 := by
    intro q
    have e : legendre n * (C ((n:ℝ)*(n+1)) * q + derivative ((1-X^2) * derivative q)) = derivative ((1-X^2) * (legendre n * derivative q - derivative (legendre n) * q)) := by
      simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow]
      have := leg_ode n
      simp [c2] at this ⊢
      linear_combination (-q) * this
    rw [e, II_deriv]
    simp
  have h2 : ∀ k : ℕ, k < n → II (legendre n * X^k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h := h1 (X^k)
      have hne : ((n:ℝ)*(n+1) - k*(k+1)) ≠ 0 := by
        have : (k:ℝ) < n := by exact_mod_cast hk
        have : (0:ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have e : legendre n * (C ((n:ℝ)*(n+1)) * X^k + derivative ((1-X^2) * derivative (X^k))) = ((n:ℝ)*(n+1) - k*(k+1)) • (legendre n * X^k) + ((k:ℝ)*(k-1)) • (legendre n * X^(k-2)) := by
        rcases k with _ | _ | k
        · simp [smul_eq_C_mul]; ring
        · simp [smul_eq_C_mul, c2]; ring
        · simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, smul_eq_C_mul, Nat.add_sub_cancel]
          simp [c2]
          ring
      rw [e, map_add, map_smul, map_smul] at h
      have h3 : ((k:ℝ)*(k-1)) • II (legendre n * X^(k-2)) = 0 := by
        rcases k with _ | _ | k
        · simp
        · simp
        · rw [ih _ (by omega) (by omega), smul_zero]
      rw [h3, add_zero, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hne
  rw [q.as_sum_range' n hq, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm (legendre n), mul_assoc, ← smul_eq_C_mul, map_smul, h2 i (Finset.mem_range.mp hi), smul_zero]

open Polynomial in
theorem leg_ne (n : ℕ) : legendre n ≠ 0 := by
  intro h
  have := leg_one n
  rw [h] at this
  simp at this

open Polynomial in
theorem leg_natDeg (n : ℕ) : (legendre n).natDegree = n :=
  le_antisymm (leg_deg n) ((leg_card n).trans (card_roots' _))

open Polynomial in
theorem root_fac (n : ℕ) (r : ℝ) (h : (legendre n).IsRoot r) : ∃ q : ℝ[X], legendre n = (X - C r) * q ∧ q.natDegree + 1 = n ∧ q ≠ 0 := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h
  have h0 : q ≠ 0 := by
    rintro rfl
    exact leg_ne n (by rw [hq, mul_zero])
  refine ⟨q, hq, ?_, h0⟩
  have := leg_natDeg n
  rw [hq, natDegree_mul (X_sub_C_ne_zero r) h0, natDegree_X_sub_C] at this
  omega

open Polynomial in
theorem root_mem (n : ℕ) (r : ℝ) (h : (legendre n).IsRoot r) : r ∈ Set.Ioo (-1:ℝ) 1 := by
  obtain ⟨q, hq, hd, h0⟩ := root_fac n r h
  have ho := orth n q (by omega)
  have e : legendre n * q = (X - C r) * q^2 := by rw [hq]; ring
  rw [e] at ho
  constructor
  · by_contra hr
    push Not at hr
    have := II_pos (X - C r) q h0 (fun x hx => by simp; linarith [hx.1]) (fun x hx => by simp; linarith [hx.1])
    linarith
  · by_contra hr
    push Not at hr
    have := II_pos (C r - X) q h0 (fun x hx => by simp; linarith [hx.2]) (fun x hx => by simp; linarith [hx.2])
    have e2 : (C r - X) * q^2 = -((X - C r) * q^2) := by ring
    rw [e2, map_neg] at this
    linarith

open Polynomial in
theorem root_card (n : ℕ) : (legendre n).roots.toFinset.card = n := by
  have hnd : (legendre n).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_contra hr
    push Not at hr
    obtain ⟨s, hs⟩ := (le_rootMultiplicity_iff (leg_ne n)).mp hr
    have h0 : s ≠ 0 := by
      rintro rfl
      exact leg_ne n (by rw [hs, mul_zero])
    have hd := leg_natDeg n
    rw [hs, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) h0, natDegree_pow, natDegree_X_sub_C] at hd
    have ho := orth n s (by omega)
    have e : legendre n * s = 1 * ((X - C r) * s)^2 := by rw [hs]; ring
    rw [e] at ho
    have := II_pos 1 ((X - C r)*s) (mul_ne_zero (X_sub_C_ne_zero r) h0) (by simp) (by simp)
    linarith
  rw [Multiset.toFinset_card_of_nodup hnd]
  exact le_antisymm ((card_roots' _).trans (leg_deg n)) (leg_card n)

open Polynomial in
theorem quad (n : ℕ) (f : ℝ[X]) (hf : f.natDegree < 2*n) :
    II f = ∑ r ∈ (legendre n).roots.toFinset, f.eval r * II (Lagrange.basis (legendre n).roots.toFinset id r) := by
  have hn : 0 < n := by omega
  have hdm := EuclideanDomain.div_add_mod f (legendre n)
  have hmod : (f % legendre n).natDegree < n := by
    have := natDegree_mod_lt f (q := legendre n) (by rw [leg_natDeg]; omega)
    rwa [leg_natDeg] at this
  have hdiv : (f / legendre n).natDegree < n := by
    by_cases h0 : f / legendre n = 0
    · rw [h0]; simpa using hn
    · have h1 : legendre n * (f / legendre n) = f - f % legendre n := by linear_combination hdm
      have h2 := natDegree_mul (leg_ne n) h0
      rw [h1, leg_natDeg] at h2
      have := natDegree_sub_le f (f % legendre n)
      have : max f.natDegree (f % legendre n).natDegree < 2*n := max_lt hf (by omega)
      omega
  have h1 : II f = II (f % legendre n) := by
    conv_lhs => rw [← hdm]
    rw [map_add, orth n _ hdiv, zero_add]
  have h2 : f % legendre n = Lagrange.interpolate (legendre n).roots.toFinset id (fun r => f.eval r) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (Function.injective_id.injOn) ?_ ?_
    · rw [root_card]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hmod)
    · intro r hr
      have hr' : (legendre n).eval r = 0 := by
        have := (mem_roots (leg_ne n)).mp (Multiset.mem_toFinset.mp hr)
        exact this
      have := congrArg (eval r) hdm
      rw [eval_add, eval_mul, hr', zero_mul, zero_add] at this
      exact this
  rw [h1, h2, Lagrange.interpolate_apply, map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

open Polynomial in
theorem weight_sum (n : ℕ) (hn : 0 < n) (hneg : (legendre n).eval (-1)^2 = 1) :
    ∑ r ∈ (legendre n).roots.toFinset, 2/((1-r^2)*((legendre n).derivative.eval r)^2) = 2 := by
  have h1 := quad n 1 (by simp; omega)
  have h2 : II 1 = 2 := by
    have : (1:ℝ[X]) = derivative X := by simp
    rw [this, II_deriv]; simp; norm_num
  rw [h2] at h1
  conv_rhs => rw [h1]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr' : (legendre n).IsRoot r := (mem_roots (leg_ne n)).mp (Multiset.mem_toFinset.mp hr)
  obtain ⟨q, hq, hd, h0⟩ := root_fac n r hr'
  obtain ⟨hm1, hm2⟩ := root_mem n r hr'
  have hLd : (legendre n).derivative = q + (X - C r) * derivative q := by
    rw [hq]; simp
  have hLr : (legendre n).derivative.eval r = q.eval r := by rw [hLd]; simp
  have hz : ∀ s ∈ (legendre n).roots.toFinset, s ≠ r → q.eval s = 0 := by
    intro s hs hsr
    have hs' : (legendre n).eval s = 0 := (mem_roots (leg_ne n)).mp (Multiset.mem_toFinset.mp hs)
    rw [hq, eval_mul] at hs'
    simp at hs'
    exact hs'.resolve_left (sub_ne_zero.mpr hsr)
  set lam := II (Lagrange.basis (legendre n).roots.toFinset id r) with hlam
  have q1 : II (q * q) = q.eval r * q.eval r * lam := by
    rw [quad n (q*q) (by have := natDegree_mul_le (p := q) (q := q); omega), Finset.sum_eq_single r]
    · rw [eval_mul]
    · intro s hs hsr
      simp [hz s hs hsr]
    · intro h; exact absurd hr h
  have q2 : II (q * derivative (legendre n)) = q.eval r * q.eval r * lam := by
    rw [quad n _ (by have := natDegree_mul_le (p := q) (q := derivative (legendre n)); have := natDegree_derivative_le (legendre n); rw [leg_natDeg] at this; omega), Finset.sum_eq_single r]
    · rw [eval_mul, hLr]
    · intro s hs hsr
      simp [hz s hs hsr]
    · intro h; exact absurd hr h
  have q3 : II (derivative ((X - C r) * (q*q))) = 2 * II (q * derivative (legendre n)) - II (q*q) := by
    have : derivative ((X - C r) * (q*q)) = (2:ℝ) • (q * derivative (legendre n)) - q*q := by
      rw [hLd, smul_eq_C_mul, show (C (2:ℝ)) = 2 from rfl]
      simp
      ring
    rw [this, map_sub, map_smul, smul_eq_mul]
  rw [II_deriv, q1, q2] at q3
  have p1 := leg_one n
  rw [hq, eval_mul] at p1 hneg
  simp only [eval_sub, eval_X, eval_C] at p1 hneg
  simp at q3
  have a1 : 0 < 1 - r := by linarith
  have a2 : 0 < 1 + r := by linarith
  have e1 : (1-r)*(1-r)*(q.eval 1 * q.eval 1) = 1 := by linear_combination ((1-r)*q.eval 1 + 1) * p1
  have e2 : (1+r)*(1+r)*(q.eval (-1) * q.eval (-1)) = 1 := by linear_combination hneg
  have e3 : 2 = lam * ((1-r^2)*(q.eval r)^2) := by
    linear_combination (1-r^2) * q3 - (1+r) * e1 - (1-r) * e2
  have hq0 : (1-r^2)*(q.eval r)^2 ≠ 0 := by
    intro h
    rw [h] at e3
    norm_num at e3
  rw [hLr, eval_one, one_mul, div_eq_iff hq0]
  exact e3

theorem mono0 (f f' : ℝ → ℝ) (T : ℝ) (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (f' t) t) (h : ∀ t ∈ Set.Icc 0 T, 0 ≤ f' t) :
    ∀ t ∈ Set.Icc 0 T, f 0 ≤ f t := by
  intro t ht
  have : MonotoneOn f (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
    · exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · rw [(hd x (interior_subset hx)).deriv]
      exact h x (interior_subset hx)
  exact this ⟨le_refl 0, ht.1.trans ht.2⟩ ht ht.1

theorem ode_lb (Y Y1 q : ℝ → ℝ) (t0 K : ℝ) (ht0 : 0 < t0) (hK : 0 < K)
    (h1 : ∀ t ∈ Set.Icc 0 t0, HasDerivAt Y (Y1 t) t)
    (h2 : ∀ t ∈ Set.Icc 0 t0, HasDerivAt Y1 (-(q t) * Y t) t)
    (hq : ∀ t ∈ Set.Icc 0 t0, K ≤ q t) (Y0 : Y 0 = 1) (Y10 : Y1 0 = 0) (Yt : Y t0 = 0)
    (pos : ∀ t ∈ Set.Icc 0 t0, 0 ≤ Y t) :
    K ≤ Y1 t0^2 ∧ ∀ Om > 0, (∀ t ∈ Set.Icc 0 t0, t < Real.pi/(2*Om) → q t ≤ Om^2) → Real.pi/(2*Om) ≤ t0 := by
  have hm : t0 ∈ Set.Icc 0 t0 := ⟨ht0.le, le_refl _⟩
  have hY1 : ∀ t ∈ Set.Icc 0 t0, Y1 t ≤ 0 := by
    intro t ht
    have := mono0 (fun t => -Y1 t) (fun t => -(-(q t) * Y t)) t0 (fun t ht => (h2 t ht).neg) (fun t ht => by
      have := pos t ht
      have := hq t ht
      have : 0 ≤ q t := by linarith
      simp only [neg_mul, neg_neg]
      positivity) t ht
    simp only [Y10] at this
    linarith
  have hE : K ≤ Y1 t0^2 := by
    have := mono0 (fun t => Y1 t^2 + K*Y t^2) (fun t => 2*Y1 t*(-(q t) * Y t) + K*(2*Y t*Y1 t)) t0 (fun t ht => by
      have := ((h2 t ht).pow 2).add (((h1 t ht).pow 2).const_mul K)
      have h' : HasDerivAt (fun t => Y1 t^2 + K*Y t^2) _ t := this
      exact h'.congr_deriv (by push_cast; ring)) (fun t ht => by
      have a := pos t ht
      have b := hq t ht
      have c := hY1 t ht
      have : 0 ≤ 2 * (q t - K) * (Y t * (-Y1 t)) := mul_nonneg (by linarith) (mul_nonneg a (by linarith))
      linarith) t0 hm
    simp only [Y0, Y10, Yt] at this
    linarith
  refine ⟨hE, fun Om hOm hqO => ?_⟩
  by_contra hlt
  push Not at hlt
  have hcos : ∀ t ∈ Set.Icc 0 t0, 0 < Real.cos (Om*t) := by
    intro t ht
    have : t < Real.pi/(2*Om) := lt_of_le_of_lt ht.2 hlt
    rw [lt_div_iff₀ (by positivity)] at this
    exact Real.cos_pos_of_mem_Ioo ⟨by have := mul_nonneg hOm.le ht.1; linarith [Real.pi_pos], by linarith⟩
  have := mono0 (fun t => Y1 t * Real.cos (Om*t) + Om * (Y t * Real.sin (Om*t))) (fun t => (Om^2 - q t)*Y t*Real.cos (Om*t)) t0 (fun t ht => by
      have hl : HasDerivAt (fun t => Om*t) Om t := by simpa using (hasDerivAt_id t).const_mul Om
      have h' : HasDerivAt (fun t => Y1 t * Real.cos (Om*t) + Om * (Y t * Real.sin (Om*t))) _ t := ((h2 t ht).mul hl.cos).add (((h1 t ht).mul hl.sin).const_mul Om)
      exact h'.congr_deriv (by ring)) (fun t ht => by
      have a := pos t ht
      have b := hqO t ht (lt_of_le_of_lt ht.2 hlt)
      have c := (hcos t ht).le
      exact mul_nonneg (mul_nonneg (by linarith) a) c) t0 hm
  simp only [Y0, Y10, Yt] at this
  simp at this
  have c := hcos t0 hm
  have d := hY1 t0 hm
  have : Y1 t0 = 0 := by nlinarith
  rw [this] at hE
  norm_num at hE
  linarith

open Polynomial in
theorem Y_derivs (p : ℝ[X]) (N c0 : ℝ) (hode : ∀ x, (x^2-1) * (derivative (derivative p)).eval x + 2*x*(derivative p).eval x - N * p.eval x = 0) (t : ℝ) (hc : 0 < Real.cos t) :
    HasDerivAt (fun t => √(Real.cos t) * p.eval (Real.sin t) / c0) ((Real.cos t*√(Real.cos t) * (derivative p).eval (Real.sin t) - Real.sin t/(2*√(Real.cos t)) * p.eval (Real.sin t))/c0) t ∧
    HasDerivAt (fun t => (Real.cos t*√(Real.cos t) * (derivative p).eval (Real.sin t) - Real.sin t/(2*√(Real.cos t)) * p.eval (Real.sin t))/c0) (-(N+1/4+1/(4*Real.cos t^2)) * (√(Real.cos t) * p.eval (Real.sin t) / c0)) t := by
  have hs : HasDerivAt (fun t => √(Real.cos t)) (-Real.sin t/(2*√(Real.cos t))) t := (Real.hasDerivAt_cos t).sqrt hc.ne'
  have hp : ∀ q : ℝ[X], HasDerivAt (fun t => q.eval (Real.sin t)) ((derivative q).eval (Real.sin t) * Real.cos t) t := fun q =>
    (q.hasDerivAt (Real.sin t)).comp t (Real.hasDerivAt_sin t)
  have s0 : 0 < √(Real.cos t) := Real.sqrt_pos.mpr hc
  have s2 : Real.cos t = √(Real.cos t)^2 := (Real.sq_sqrt hc.le).symm
  have hS := Real.sin_sq_add_cos_sq t
  have ho := hode (Real.sin t)
  constructor
  · refine ((hs.mul (hp p)).div_const c0).congr_deriv ?_
    generalize √(Real.cos t) = s at *
    rw [s2]
    field_simp
    ring
  · have h' : HasDerivAt (fun t => (Real.cos t*√(Real.cos t) * (derivative p).eval (Real.sin t) - Real.sin t/(2*√(Real.cos t)) * p.eval (Real.sin t))/c0) _ t := (((((Real.hasDerivAt_cos t).mul hs).mul (hp (derivative p))).sub (((Real.hasDerivAt_sin t).div (hs.const_mul 2) (by positivity)).mul (hp p))).div_const c0)
    refine h'.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply]
    generalize √(Real.cos t) = s at *
    generalize Real.sin t = S at *
    generalize eval S p = p0 at *
    generalize eval S (derivative p) = p1 at *
    generalize eval S (derivative (derivative p)) = p2 at *
    rw [s2] at hS ⊢
    have e2 : p2 = (2*S*p1 - N*p0)/s^4 := by
      rw [eq_div_iff (by positivity)]
      linear_combination p2*hS - ho
    have e3 : S^2 = 1 - s^4 := by linarith
    rw [e2, ← sub_eq_zero]
    field_simp
    ring_nf
    rw [e3]
    ring

theorem final_ineq {A e v : ℝ} (hA : 2.467 < A) (hA' : A < 2.4675) (he : 0 < e) (he' : e ≤ 1/100) (hv0 : 0 < v)
   (hv : v^2*(1+e/4+5/8*e^2) = 1) : 1 + A*e/3 < v*(1+A*e/3*v^2+2*A^2*e^2/15*v^4)*((1+e/4)*(1-e/8)) := by
  have h1 : 1 - (e/4+5/8*e^2) ≤ v^2 := by nlinarith [sq_nonneg (e/4+5/8*e^2), sq_nonneg v]
  have h2 : 1 - 2*(e/4+5/8*e^2) ≤ v^4 := by nlinarith [sq_nonneg (v^2-1)]
  have h3 : 1 - (e/4+5/8*e^2)/2 ≤ v := by
    by_contra h
    push Not at h
    have h5 : v^2 < (1 - (e/4+5/8*e^2)/2)^2 := by gcongr
    have h6 : v^2*(1+e/4+5/8*e^2) < (1 - (e/4+5/8*e^2)/2)^2*(1+e/4+5/8*e^2) := by gcongr
    rw [hv] at h6
    set d := e/4+5/8*e^2 with hd
    have hd0 : 0 < d := by positivity
    have hd1 : d < 1 := by nlinarith
    have : (1-d/2)^2*(1+d) = 1 - d^2*(3/4 - d/4) := by ring
    have h7 : (1-d/2)^2*(1+e/4+5/8*e^2) = (1-d/2)^2*(1+d) := by rw [hd]; ring
    rw [h7, this] at h6
    have : 0 < d^2*(3/4-d/4) := mul_pos (by positivity) (by linarith)
    linarith
  have hd : e/4+5/8*e^2 ≤ 1/100 := by nlinarith
  have h4 : (1 - (e/4+5/8*e^2)/2)*(1+A*e/3*(1 - (e/4+5/8*e^2))+2*A^2*e^2/15*(1 - 2*(e/4+5/8*e^2)))*((1+e/4)*(1-e/8)) ≤ v*(1+A*e/3*v^2+2*A^2*e^2/15*v^4)*((1+e/4)*(1-e/8)) := by
    have : 0 ≤ 1 - e/8 := by linarith
    have : 0 ≤ 1 - 2*(e/4+5/8*e^2) := by linarith
    have : 0 ≤ 1 - (e/4+5/8*e^2) := by linarith
    have : 0 ≤ A := by linarith
    gcongr
  refine lt_of_lt_of_le ?_ h4
  have b0 : 0.24 < 2*A^2/15 - A/12 - 23/64 := by nlinarith
  have b1 : -2 < -A^2/15 - 21*A/64 - 9/256 := by nlinarith
  have b2 : -2 < -103*A^2/480 + 7*A/384 + 5/512 := by nlinarith
  have b3 : 0 < 37*A^2/1920 + 83*A/1024 := by positivity
  have b4 : 0 < 61*A^2/960 + 5*A/768 := by positivity
  have b5 : 0 < A^2/192 - 25*A/12288 := by nlinarith
  have b6 : -1 < -5*A^2/3072 := by nlinarith
  have key : (1 - (e/4+5/8*e^2)/2)*(1+A*e/3*(1 - (e/4+5/8*e^2))+2*A^2*e^2/15*(1 - 2*(e/4+5/8*e^2)))*((1+e/4)*(1-e/8)) - (1+A*e/3) = e^2*((2*A^2/15 - A/12 - 23/64) + (-A^2/15 - 21*A/64 - 9/256)*e + (-103*A^2/480 + 7*A/384 + 5/512)*e^2 + (37*A^2/1920 + 83*A/1024)*e^3 + (61*A^2/960 + 5*A/768)*e^4 + (A^2/192 - 25*A/12288)*e^5 + (-5*A^2/3072)*e^6) := by ring
  have k1 : -2*e ≤ (-A^2/15 - 21*A/64 - 9/256)*e := by gcongr
  have k2 : -2*e^2 ≤ (-103*A^2/480 + 7*A/384 + 5/512)*e^2 := by gcongr
  have k3 : 0 ≤ (37*A^2/1920 + 83*A/1024)*e^3 := by positivity
  have k4 : 0 ≤ (61*A^2/960 + 5*A/768)*e^4 := by positivity
  have k5 : 0 ≤ (A^2/192 - 25*A/12288)*e^5 := by positivity
  have k6 : -1*e^6 ≤ (-5*A^2/3072)*e^6 := by gcongr
  have e2 : e^2 ≤ 1/100 := by nlinarith
  have e6 : e^6 ≤ 1/100 := (pow_le_pow_left₀ he.le he' 6).trans (by norm_num)
  have : 0 < e^2*((2*A^2/15 - A/12 - 23/64) + (-A^2/15 - 21*A/64 - 9/256)*e + (-103*A^2/480 + 7*A/384 + 5/512)*e^2 + (37*A^2/1920 + 83*A/1024)*e^3 + (61*A^2/960 + 5*A/768)*e^4 + (A^2/192 - 25*A/12288)*e^5 + (-5*A^2/3072)*e^6) := mul_pos (by positivity) (by linarith)
  linarith

theorem num1 {e c : ℝ} (he : 0 < e) (he' : e ≤ 1/1600) (hc : 1 - 2.4675*e ≤ c) : 1 ≤ (1+5/2*e)*c := by
  have h : 1 ≤ (1+5/2*e)*(1 - 2.4675*e) := by nlinarith
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

theorem num2 {v e : ℝ} (he : 0 < e) (h : v^2*(1+e/4+5/8*e^2) = 1) : v^2 ≤ 1 := by
  have := mul_nonneg (sq_nonneg v) (show 0 ≤ e/4+5/8*e^2 by positivity)
  linarith

open Polynomial in
theorem leg_even (m : ℕ) (r : ℝ) : (legendre (2*m)).eval (-r) = (legendre (2*m)).eval r := by
  conv_rhs => rw [← leg_neg m]
  simp

open Polynomial in
theorem leg_d_even (m : ℕ) (r : ℝ) : ((legendre (2*m)).derivative.eval (-r))^2 = ((legendre (2*m)).derivative.eval r)^2 := by
  have h := congrArg (fun p => eval r (derivative p)) (leg_neg m)
  simp [derivative_comp] at h
  rw [← h]; ring

open Polynomial in
theorem leg_d0 (m : ℕ) : (legendre (2*m)).derivative.eval 0 = 0 := by
  have h := congrArg (fun p => eval 0 (derivative p)) (leg_neg m)
  simp only [derivative_comp, eval_mul, eval_comp, eval_neg, eval_X, derivative_neg, derivative_X, eval_one, neg_zero] at h
  linarith

set_option maxHeartbeats 2000000 in
open Polynomial in
theorem analysis (m : ℕ) (hm : 20 ≤ m) (x0 : ℝ) (h0 : 0 < x0) (h1 : x0 < 1) (hr : (legendre (2*m)).eval x0 = 0)
    (hn : ∀ x, 0 ≤ x → x < x0 → (legendre (2*m)).eval x ≠ 0) :
    Real.pi^2/(12*(((2*m : ℕ):ℝ) + (1:ℝ)/2)^2) < x0*((1-x0^2)*((legendre (2*m)).derivative.eval x0)^2) - 1 := by
  have hd0 := leg_d0 m
  have hode : ∀ x, (x^2-1) * (derivative (derivative (legendre (2*m)))).eval x + 2*x*(derivative (legendre (2*m))).eval x - ((2*m:ℕ):ℝ)*(((2*m:ℕ):ℝ)+1) * (legendre (2*m)).eval x = 0 := by
    intro x
    have := congrArg (eval x) (leg_ode (2*m))
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C, eval_ofNat, eval_zero] using this
  have hP0 := wallis_lb m
  rw [← leg_zero m] at hP0
  generalize legendre (2*m) = p at *
  set c0 := p.eval 0 with hc0
  have c0ne : c0 ≠ 0 := hn 0 le_rfl h0
  have hpi := Real.pi_pos
  set N : ℝ := ((2*m:ℕ):ℝ)*(((2*m:ℕ):ℝ)+1) with hN
  set k : ℝ := ((2*m : ℕ):ℝ) + (1:ℝ)/2 with hk
  have hk40 : 40 ≤ k := by
    have : (20:ℝ) ≤ m := by exact_mod_cast hm
    rw [hk]; push_cast; linarith
  have hNk : N + 1/4 = k^2 := by rw [hN, hk]; ring
  set t0 := Real.arcsin x0 with ht0
  have hst : Real.sin t0 = x0 := Real.sin_arcsin (by linarith) h1.le
  have t0pos : 0 < t0 := Real.arcsin_pos.mpr h0
  have t0lt : t0 < Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr h1
  have hcos : ∀ t ∈ Set.Icc 0 t0, 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : ∀ x, 0 ≤ x → x ≤ x0 → 0 ≤ p.eval x / c0 := by
    intro x hx hx0
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn (fun x => p.eval x / c0) (Set.Icc 0 x) := (p.continuous.div_const c0).continuousOn
    have hmem : (0:ℝ) ∈ Set.Icc (p.eval x / c0) (p.eval 0 / c0) := ⟨hneg.le, by rw [← hc0, div_self c0ne]; norm_num⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx hcont hmem
    have hy1 : p.eval y = 0 := by
      have : p.eval y / c0 = 0 := hy0
      exact (div_eq_zero_iff.mp this).resolve_right c0ne
    have hyx : y ≠ x := by
      rintro rfl
      rw [hy1] at hneg; simp at hneg
    have : y < x := lt_of_le_of_ne hy.2 hyx
    exact hn y hy.1 (by linarith) hy1
  obtain ⟨hE, hT⟩ := ode_lb _ _ (fun t => N+1/4+1/(4*Real.cos t^2)) t0 (k^2+1/4) t0pos (by positivity)
    (fun t ht => (Y_derivs p N c0 hode t (hcos t ht)).1) (fun t ht => (Y_derivs p N c0 hode t (hcos t ht)).2)
    (fun t ht => by
      have a := hcos t ht
      have b : Real.cos t^2 ≤ 1 := by nlinarith [Real.cos_le_one t]
      have : (1:ℝ)/4 ≤ 1/(4*Real.cos t^2) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith)
    (by simp [← hc0, c0ne]) (by simp [hd0]) (by simp only [hst, hr]; simp)
    (fun t ht => by
      have a := hcos t ht
      have b : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
      have c : Real.sin t ≤ x0 := by
        rw [← hst]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) t0lt.le ht.2
      rw [mul_div_assoc]
      exact mul_nonneg (Real.sqrt_nonneg _) (hpos _ b c))
  have hkp : 0 < k := by linarith
  set e : ℝ := 1/k^2 with he
  have hepos : 0 < e := by positivity
  have hek : e * k^2 = 1 := by rw [he]; field_simp
  have hele : e ≤ 1/1600 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  set Om := √(k^2+1/4+5/8*e) with hOm
  have hOm2 : Om^2 = k^2+1/4+5/8*e := Real.sq_sqrt (by positivity)
  have hOmp : 0 < Om := Real.sqrt_pos.mpr (by positivity)
  set A := (Real.pi/2)^2 with hA
  have hA1 : 2.467 < A := by rw [hA]; nlinarith [Real.pi_gt_d6]
  have hA2 : A < 2.4675 := by rw [hA]; nlinarith [Real.pi_lt_d6]
  set v := k/Om with hv
  have hvp : 0 < v := by positivity
  have hv2 : v^2*(1+e/4+5/8*e^2) = 1 := by
    rw [hv, div_pow, hOm2, div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)]
    linear_combination (1/4 + 5/8*e)*hek
  have hv1 : v^2 ≤ 1 := num2 hepos hv2
  set T := Real.pi/(2*Om) with hTdef
  have hTv : T = Real.pi/2 * v/k := by rw [hTdef, hv]; field_simp
  have hTp : 0 < T := by positivity
  have hT2 : T^2 = A*e*v^2 := by rw [hTv, hA, he]; field_simp
  have s3 : T^2 ≤ 2.4675*e := by
    rw [hT2]
    have a1 : A*e*v^2 ≤ A*e*1 := mul_le_mul_of_nonneg_left hv1 (by positivity)
    have a2 : A*e ≤ 2.4675*e := mul_le_mul_of_nonneg_right hA2.le hepos.le
    linarith
  have hT0 : T ≤ t0 := by
    refine hT Om hOmp (fun t ht htT => ?_)
    have a := hcos t ht
    have s1 : Real.sin t ≤ t := Real.sin_le ht.1
    have s0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
    have s2 : Real.sin t^2 ≤ T^2 := pow_le_pow_left₀ s0 (by linarith) 2
    have s4 : 1 - 2.4675*e ≤ Real.cos t^2 := by linarith [Real.sin_sq_add_cos_sq t]
    have s5 := num1 hepos hele s4
    have s6 : 1/(4*Real.cos t^2) ≤ 1/4+5/8*e := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [hOm2]; linarith
  have htan : T + T^3/3 + 2*T^5/15 ≤ Real.tan t0 := by
    refine (tan_lb hTp.le (by linarith)).trans ?_
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, t0lt⟩ hT0
  have hP : 2/(Real.pi*k) * (1 - e/8) ≤ c0^2 := by
    refine le_trans (le_of_eq ?_) hP0
    rw [he, hk]; push_cast
    congr 1
    field_simp
  have hcp := hcos t0 ⟨t0pos.le, le_rfl⟩
  have hval : x0*((1-x0^2)*((derivative p).eval x0)^2) = Real.tan t0 * (((Real.cos t0*√(Real.cos t0) * (derivative p).eval (Real.sin t0) - Real.sin t0/(2*√(Real.cos t0)) * p.eval (Real.sin t0))/c0)^2 * c0^2) := by
    rw [hst, hr, Real.tan_eq_sin_div_cos, hst]
    have h2 : √(Real.cos t0)^2 = Real.cos t0 := Real.sq_sqrt hcp.le
    have h3 : 1 - x0^2 = Real.cos t0^2 := by rw [← hst]; linarith [Real.sin_sq_add_cos_sq t0]
    rw [h3, mul_zero, sub_zero, div_pow, mul_pow, mul_pow, h2]
    field_simp
  have hfin := final_ineq hA1 hA2 hepos (by linarith) hvp hv2
  have hlow : (T + T^3/3 + 2*T^5/15) * ((k^2+1/4) * (2/(Real.pi*k) * (1 - e/8))) ≤ x0*((1-x0^2)*((derivative p).eval x0)^2) := by
    rw [hval]
    have h8 : 0 ≤ 1 - e/8 := by linarith
    have h9 : 0 ≤ Real.tan t0 := le_trans (by positivity) htan
    exact mul_le_mul htan (mul_le_mul hE hP (by positivity) (sq_nonneg _)) (by positivity) h9
  have heq : (T + T^3/3 + 2*T^5/15) * ((k^2+1/4) * (2/(Real.pi*k) * (1 - e/8))) = v*(1+A*e/3*v^2+2*A^2*e^2/15*v^4)*((1+e/4)*(1-e/8)) := by
    have q1 : T + T^3/3 + 2*T^5/15 = Real.pi/2*v/k * (1+A*e/3*v^2+2*A^2*e^2/15*v^4) := by
      calc T + T^3/3 + 2*T^5/15 = T*(1+T^2/3+2*(T^2)^2/15) := by ring
        _ = _ := by rw [hT2, hTv]; ring
    have q2 : k^2+1/4 = k^2*(1+e/4) := by linear_combination (-1/4)*hek
    rw [q1, q2]
    clear_value e v A
    field_simp
  rw [heq] at hlow
  have hl : Real.pi^2/(12*k^2) = A*e/3 := by rw [hA, he]; field_simp; norm_num
  rw [hl]
  linarith

open Polynomial in
theorem nodes_ex (m : ℕ) (hm : 0 < m) : ∃ x : Fin (2*m) → ℝ, Nodes x ∧ (∀ r, (legendre (2*m)).IsRoot r → ∃ i, x i = r) ∧
    ∑ i, weight x i = 2 ∧ (∀ i, x (Fin.rev i) = - x i) := by
  set S := (legendre (2*m)).roots.toFinset with hS
  have hSm : ∀ r, r ∈ S ↔ (legendre (2*m)).IsRoot r := by
    intro r
    rw [hS, Multiset.mem_toFinset, mem_roots (leg_ne _)]
  have hc : S.card = 2*m := root_card (2*m)
  have hr : ∀ i, (legendre (2*m)).IsRoot (S.orderEmbOfFin hc i) := fun i => (hSm _).mp (S.orderEmbOfFin_mem hc i)
  refine ⟨S.orderEmbOfFin hc, ⟨(S.orderEmbOfFin hc).strictMono, fun i => ⟨hr i, root_mem _ _ (hr i)⟩⟩, ?_, ?_, ?_⟩
  · intro r h
    have : r ∈ Set.range (S.orderEmbOfFin hc) := by
      rw [Finset.range_orderEmbOfFin]; exact (hSm r).mpr h
    exact this
  · rw [← weight_sum (2*m) (by omega) (by rw [leg_even, leg_one]; norm_num), ← hS]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S hc]
    rw [Finset.sum_map]
    rfl
  · intro i
    have h := Finset.orderEmbOfFin_unique hc (f := fun i => - S.orderEmbOfFin hc (Fin.rev i)) (fun i => by
      rw [hSm]
      have := hr (Fin.rev i)
      show eval _ _ = 0
      rw [leg_even]; exact this) (fun a b hab => by
      have : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
      have := (S.orderEmbOfFin hc).strictMono this
      simp only
      linarith)
    have := congrFun h i
    linarith

theorem main_aux (m : ℕ) (x : Fin (2*m) → ℝ) (i : Fin (2*m)) (hi : i.val = m)
   (hs : ∑ i, weight x i = 2) (hrev : ∀ i, x (Fin.rev i) = - x i) : secondary x i = weight x i / 2 := by
  have hw : ∀ i, weight x (Fin.rev i) = weight x i := by
    intro i
    unfold weight
    rw [hrev, leg_d_even, neg_sq]
  have h1 : (∑ j : Fin (2*m), if j.val < m then weight x j else 0) = ∑ j : Fin (2*m), if j.val < m then 0 else weight x j := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fin.revPerm_apply, hw, Fin.val_rev]
    have := j.2
    by_cases h : j.val < m
    · rw [if_neg (by omega), if_pos h]
    · rw [if_pos (by omega), if_neg h]
  have h2 : (∑ j : Fin (2*m), if j.val < m then weight x j else 0) + (∑ j : Fin (2*m), if j.val < m then 0 else weight x j) = 2 := by
    rw [← Finset.sum_add_distrib, ← hs]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp
  have h3 : (∑ j : Fin (2*m), if j.val < m+1 then weight x j else 0) = (∑ j : Fin (2*m), if j.val < m then weight x j else 0) + weight x i := by
    have : weight x i = ∑ j : Fin (2*m), if j = i then weight x j else 0 := by simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hji : j = i ↔ j.val = m := by rw [Fin.ext_iff, hi]
    by_cases h : j.val < m
    · rw [if_pos (by omega), if_pos h, if_neg (by rw [hji]; omega), add_zero]
    · by_cases h' : j.val = m
      · rw [if_pos (by omega), if_neg h, if_pos (hji.mpr h'), zero_add]
      · rw [if_neg (by omega), if_neg h, if_neg (by rw [hji]; omega), zero_add]
  unfold secondary boundary
  rw [hi, h3]
  linarith

end Prove2MeLopezPousoSeguraNodes.Proof_eventual_even_failure

open Prove2MeLopezPousoSeguraNodes.Proof_eventual_even_failure

theorem Prove2MeLopezPousoSeguraNodes.eventual_even_failure :
    ∃ M : ℕ, ∀ m ≥ M, ∃ (x : Fin (2*m) → ℝ) (i : Fin (2*m)),
      Nodes x ∧ i.val=m ∧ 0 < x i ∧ secondary x i ≠ 0 ∧
      (∀ j, 0 < x j → x i ≤ x j) ∧
      Real.pi^2/(12*((2*m : ℕ)+ (1:ℝ)/2)^2) < x i/secondary x i-1 := by
  refine ⟨20, fun m hm => ?_⟩
  have hm0 : 0 < m := by omega
  obtain ⟨x, hx, hall, hs, hrev⟩ := nodes_ex m hm0
  have hi : (⟨m, by omega⟩ : Fin (2*m)).val = m := rfl
  generalize (⟨m, by omega⟩ : Fin (2*m)) = i at hi
  have hlow : ∀ j : Fin (2*m), j.val < m → x j < 0 := by
    intro j hj
    have : j < Fin.rev j := by rw [Fin.lt_def, Fin.val_rev]; omega
    have := hx.1 this
    rw [hrev] at this; linarith
  have hipos : 0 < x i := by
    have : Fin.rev i < i := by rw [Fin.lt_def, Fin.val_rev]; omega
    have := hx.1 this
    rw [hrev] at this; linarith
  have hmin : ∀ j, 0 ≤ x j → x i ≤ x j := by
    intro j hj
    refine hx.1.monotone ?_
    rw [Fin.le_def, hi]
    by_contra h
    have := hlow j (by omega)
    linarith
  obtain ⟨hroot, hI⟩ := hx.2 i
  have han := analysis m hm (x i) hipos hI.2 hroot (fun y hy hyx hy0 => by
    obtain ⟨j, hj⟩ := hall y hy0
    have := hmin j (by rw [hj]; exact hy)
    linarith)
  have hsec := main_aux m x i hi hs hrev
  have hpos : 0 < (1-(x i)^2)*((legendre (2*m)).derivative.eval (x i))^2 := by
    have h1 : 0 < Real.pi^2/(12*(((2*m : ℕ):ℝ) + (1:ℝ)/2)^2) := by have := Real.pi_pos; positivity
    exact pos_of_mul_pos_right (show 0 < x i * _ by linarith) hipos.le
  have hw : weight x i = 2/((1-(x i)^2)*((legendre (2*m)).derivative.eval (x i))^2) := rfl
  have hw0 : 0 < weight x i := by rw [hw]; positivity
  refine ⟨x, i, hx, hi, hipos, by rw [hsec]; positivity, fun j hj => hmin j hj.le, ?_⟩
  refine han.trans_le (le_of_eq ?_)
  rw [hsec, hw]
  generalize (1-(x i)^2)*((legendre (2*m)).derivative.eval (x i))^2 = w at hpos
  field_simp
