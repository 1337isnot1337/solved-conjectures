-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosHerzogPiranianUnivalentSeries.Proof_exponent_obstruction.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosHerzogPiranianUnivalentSeries

open Prove2MeErdosHerzogPiranianUnivalentSeries

namespace Prove2MeErdosHerzogPiranianUnivalentSeries.Proof_exponent_obstruction

lemma weight_ge (p x : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 0.99) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    3 ≤ (x^2 - p) * (21:ℝ)^(2*(2 - x)) := by
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q^2 = p := ⟨√p, Real.sqrt_nonneg _, Real.sq_sqrt hp0⟩
  have hq1 : q < 1 := by nlinarith
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 - x) (w₂ := x - 1) (p₁ := 1 - q) (p₂ := 2 - q) (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  have h2 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 - x) (w₂ := x - 1) (p₁ := 1 + q) (p₂ := 2 + q) (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  have e1 : (2 - x) * (1 - q) + (x - 1) * (2 - q) = x - q := by ring
  have e2 : (2 - x) * (1 + q) + (x - 1) * (2 + q) = x + q := by ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 : ((1 - q)^(2-x) * (2 - q)^(x-1)) * ((1 + q)^(2-x) * (2 + q)^(x-1)) ≤ (x - q) * (x + q) := by
    apply mul_le_mul h1 h2 _ (by linarith)
    apply mul_nonneg <;> apply Real.rpow_nonneg <;> linarith
  have e3 : ((1 - q)^(2-x) * (2 - q)^(x-1)) * ((1 + q)^(2-x) * (2 + q)^(x-1)) = (1-p)^(2-x) * (4-p)^(x-1) := by
    have : (1 - p) = (1-q)*(1+q) := by rw [← hq]; ring
    rw [this]
    have : (4 - p) = (2-q)*(2+q) := by rw [← hq]; ring
    rw [this, Real.mul_rpow (by linarith) (by linarith), Real.mul_rpow (by linarith) (by linarith)]
    ring
  have e4 : (21:ℝ)^(2*(2 - x)) = (441:ℝ)^(2-x) := by
    rw [Real.rpow_mul (by norm_num)]; norm_num
  have h5 : (3:ℝ)^(2-x) ≤ (1-p)^(2-x) * 441^(2-x) := by
    rw [← Real.mul_rpow (by linarith) (by norm_num)]
    apply Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
  have h6 : (3:ℝ)^(x-1) ≤ (4-p)^(x-1) := by
    apply Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
  have e7 : (3:ℝ) = 3^(2-x) * 3^(x-1) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf; simp
  rw [e4]
  calc (3:ℝ) = 3^(2-x) * 3^(x-1) := e7
    _ ≤ ((1-p)^(2-x) * 441^(2-x)) * (4-p)^(x-1) := mul_le_mul h5 h6 (by positivity) (le_trans (by positivity) h5)
    _ = ((1-p)^(2-x) * (4-p)^(x-1)) * 441^(2-x) := by ring
    _ ≤ (x^2 - p) * 441^(2-x) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← e3, ← hq]; linarith [h3]

lemma log21 : (3.02:ℝ) < Real.log 21 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 3.02 = (Real.exp 1)^3 * Real.exp 0.02 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h3 : Real.exp 0.02 ≤ 1 / 0.98 := by
    have := Real.add_one_le_exp (-0.02:ℝ)
    rw [Real.exp_neg] at this
    have h4 := Real.exp_pos 0.02
    rw [le_div_iff₀ (by norm_num)]
    have : (0.98:ℝ) ≤ (Real.exp 0.02)⁻¹ := by linarith
    calc Real.exp 0.02 * 0.98 ≤ Real.exp 0.02 * (Real.exp 0.02)⁻¹ := by gcongr
      _ = 1 := by field_simp
  have h5 : (Real.exp 1)^3 ≤ 2.7182818286^3 := by gcongr
  rw [h2]
  calc _ ≤ (2.7182818286:ℝ)^3 * (1/0.98) := by gcongr
    _ < 21 := by norm_num

lemma doubling (b : ℕ → ℂ)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun m : ℕ => ‖b m‖^2 * r^(2*m)) ∧
      Summable (fun m : ℕ => (m:ℝ)^2 * ‖b m‖^2 * r^(2*m)) ∧
      (1 - r^2)^2 * ∑' m : ℕ, (m:ℝ)^2 * ‖b m‖^2 * r^(2*m) ≤ 36 * r^2 * ∑' m : ℕ, ‖b m‖^2 * r^(2*m))
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (2*N), ‖b m‖^2 ≤ 64828 * ∑ m ∈ Finset.range N, ‖b m‖^2 := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  set L := Real.log 21 with hL
  have hL3 := log21
  rw [← hL] at hL3
  set r := Real.exp (-(L / N)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; have : 0 < L / N := by positivity
                         linarith
  obtain ⟨s0, s2, hi⟩ := hs r hr0.le hr1
  have hpow : ∀ m : ℕ, r^(2*m) = (21:ℝ)^(-(2*((m:ℝ)/N))) := by
    intro m
    rw [hr, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num), ← hL]
    congr 1; push_cast; field_simp
  have hsinh : 2 * r * (L/N) ≤ 1 - r^2 := by
    have h := Real.self_le_sinh_iff.mpr (show 0 ≤ L/N by positivity)
    rw [Real.sinh_eq] at h
    have e : Real.exp (L/N) * r = 1 := by rw [hr, ← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*r by positivity)
    rw [← hr] at this
    nlinarith
  set S0 := ∑' m : ℕ, ‖b m‖^2 * r^(2*m)
  set S2 := ∑' m : ℕ, (m:ℝ)^2 * ‖b m‖^2 * r^(2*m)
  have hS2 : 0 ≤ S2 := tsum_nonneg (fun m => by positivity)
  set p := 9 / L^2 with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 0.99 := by
    rw [hp, div_le_iff₀ (by positivity)]; nlinarith
  have key : S2 / N^2 ≤ p * S0 := by
    have h1 : (2 * r * (L/N))^2 * S2 ≤ 36 * r^2 * S0 := by
      refine le_trans ?_ hi
      gcongr
    have h2 : (2 * r * (L/N))^2 * S2 = (4 * r^2 * L^2) * (S2/N^2) := by field_simp; ring
    have h3 : 36 * r^2 * S0 = (4 * r^2 * L^2) * (p * S0) := by rw [hp]; field_simp; ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  let c : ℕ → ℝ := fun m => (((m:ℝ)/N)^2 - p) * (‖b m‖^2 * r^(2*m))
  have hc : HasSum c (S2/N^2 - p * S0) := by
    have := (s2.hasSum.div_const ((N:ℝ)^2)).sub (s0.hasSum.mul_left p)
    refine this.congr_fun (fun m => ?_)
    simp only [c]; ring
  have hcge : ∀ m, N ≤ m → 0 ≤ c m := by
    intro m hm
    have : (1:ℝ) ≤ (m:ℝ)/N := by rw [le_div_iff₀ hN0]; simpa using (by exact_mod_cast hm : (N:ℝ) ≤ m)
    apply mul_nonneg _ (by positivity)
    nlinarith
  have h1 : ∑ m ∈ Finset.range (2*N), c m ≤ 0 := by
    refine le_trans (sum_le_hasSum _ (fun m hm => hcge m ?_) hc) (by linarith)
    simp at hm; omega
  rw [two_mul, Finset.sum_range_add] at h1 ⊢
  have h2 : ∀ m ∈ Finset.range N, -‖b m‖^2 ≤ c m := by
    intro m hm
    have h3 : r^(2*m) ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have h4 : 0 < r^(2*m) := by positivity
    have h5 : -1 ≤ (((m:ℝ)/N)^2 - p) := by nlinarith [sq_nonneg ((m:ℝ)/N)]
    have h6 : 0 ≤ ‖b m‖^2 := by positivity
    have h7 : ‖b m‖^2 * r^(2*m) ≤ ‖b m‖^2 := by nlinarith
    have h8 : 0 ≤ ‖b m‖^2 * r^(2*m) := by positivity
    simp only [c]; nlinarith
  have h3 : ∀ m ∈ Finset.range N, 3/21^4 * ‖b (N+m)‖^2 ≤ c (N+m) := by
    intro m hm
    have hm' : (m:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hm).le
    have hw := weight_ge p (((N+m:ℕ):ℝ)/N) hp0 hp1 (by rw [le_div_iff₀ hN0]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) (by rw [div_le_iff₀ hN0]; push_cast; linarith)
    have e : (21:ℝ)^(2*(2 - ((N+m:ℕ):ℝ)/N)) = 21^4 * r^(2*(N+m)) := by
      rw [hpow, mul_sub, sub_eq_add_neg, Real.rpow_add (by norm_num)]
      norm_num
    rw [e] at hw
    simp only [c]
    have h6 : 0 ≤ ‖b (N+m)‖^2 := by positivity
    have := mul_le_mul_of_nonneg_right hw h6
    linarith
  have h4 := Finset.sum_le_sum h2
  have h5 := Finset.sum_le_sum h3
  rw [← Finset.mul_sum] at h5
  rw [Finset.sum_neg_distrib] at h4
  norm_num at h5 ⊢
  linarith

lemma block_sum (g : ℕ → ℝ) (T : ℕ) :
    ∑ j ∈ Finset.range T, ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), g n = ∑ n ∈ Finset.Ioc (α := ℕ) 1 (2^T), g n := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_consecutive _ Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (by omega))]

lemma summable_of_blocks (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (h : Summable (fun j : ℕ => ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), g n)) : Summable g := by
  apply summable_of_sum_range_le (c := g 0 + g 1 + ∑' j : ℕ, ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), g n) hg
  intro T
  have h1 := h.sum_le_tsum (Finset.range T) (fun j _ => Finset.sum_nonneg (fun n _ => hg n))
  rw [block_sum] at h1
  have h2 : ∑ n ∈ Finset.range T, g n ≤ ∑ n ∈ ({0,1} ∪ Finset.Ioc 1 (2^T) : Finset ℕ), g n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have := Nat.lt_two_pow_self (n := T)
      simp at hn ⊢; omega
    · intro n _ _; exact hg n
  have h3 := Finset.sum_union_inter (s₁ := ({0,1} : Finset ℕ)) (s₂ := Finset.Ioc 1 (2^T)) (f := g)
  have h4 : 0 ≤ ∑ n ∈ ({0,1} : Finset ℕ) ∩ Finset.Ioc 1 (2^T), g n := Finset.sum_nonneg (fun n _ => hg n)
  rw [Finset.sum_pair (by norm_num)] at h3
  linarith

lemma blocks_summable (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (h : Summable g) :
    Summable (fun j : ℕ => ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), g n) := by
  apply summable_of_sum_range_le (c := ∑' n, g n) (fun j => Finset.sum_nonneg (fun n _ => hg n))
  intro T
  rw [block_sum]
  exact h.sum_le_tsum _ (fun n _ => hg n)

lemma occ_succ (E : Set ℕ) (J : ℕ) :
    ((shell E J).Nonempty → occupiedCount E (J+1) = occupiedCount E J + 1) ∧
    (¬ (shell E J).Nonempty → occupiedCount E (J+1) = occupiedCount E J) := by
  unfold occupiedCount
  rw [Finset.range_add_one, Finset.filter_insert]
  constructor
  · intro h
    rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
  · intro h
    rw [if_neg h]

lemma occ_mono (E : Set ℕ) {i J : ℕ} (h : i ≤ J) : occupiedCount E i ≤ occupiedCount E J := by
  unfold occupiedCount
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.range_subset_range.mpr h

lemma occ_le (E : Set ℕ) (J : ℕ) : occupiedCount E J ≤ J := by
  unfold occupiedCount
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma deficit_occ (E : Set ℕ) (J : ℕ) (h : (shell E J).Nonempty) :
    deficit E (J+1) ≤ deficit E J - 15 := by
  conv_lhs => unfold deficit
  apply Finset.sup_le
  intro i hi
  rw [(occ_succ E J).1 h]
  rw [Finset.mem_range] at hi
  by_cases hi2 : i = J + 1
  · subst hi2; simp
  · have h1 : J - i - 16 * (occupiedCount E J - occupiedCount E i) ≤ deficit E J := by
      unfold deficit
      exact Finset.le_sup (f := fun i => J - i - 16 * (occupiedCount E J - occupiedCount E i)) (Finset.mem_range.mpr (by omega))
    have h2 := occ_mono E (show i ≤ J by omega)
    omega

lemma deficit_emp (E : Set ℕ) (J : ℕ) (h : ¬ (shell E J).Nonempty) :
    deficit E (J+1) ≤ deficit E J + 1 := by
  conv_lhs => unfold deficit
  apply Finset.sup_le
  intro i hi
  rw [(occ_succ E J).2 h]
  rw [Finset.mem_range] at hi
  by_cases hi2 : i = J + 1
  · subst hi2; simp
  · have h1 : J - i - 16 * (occupiedCount E J - occupiedCount E i) ≤ deficit E J := by
      unfold deficit
      exact Finset.le_sup (f := fun i => J - i - 16 * (occupiedCount E J - occupiedCount E i)) (Finset.mem_range.mpr (by omega))
    omega

lemma shellMass_eq (E : Set ℕ) (j : ℕ) :
    shellMass E j = ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), Set.indicator E (fun n : ℕ => (n:ℝ)⁻¹) n := by
  classical
  unfold shellMass shell
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  simp [Set.indicator_apply]

lemma shell_empty_zero (α : ℕ → ℝ) (E : Set ℕ) (hE : ∀ n, 0 < n → α n ≠ 0 → n ∈ E) (j : ℕ)
    (h : ¬ (shell E j).Nonempty) : ∀ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), α n = 0 := by
  intro n hn
  by_contra h1
  apply h
  refine ⟨n, ?_⟩
  classical
  unfold shell
  apply Finset.mem_filter.mpr
  refine ⟨hn, hE n ?_ h1⟩
  rw [Finset.mem_Ioc] at hn
  omega

lemma div_of_weighted (E : Set ℕ)
    (h : ¬ Summable (fun j : ℕ => shellMass E j / (2 : ℝ) ^ deficit E (j + 1))) : DivergentReciprocals E := by
  intro hs
  apply h
  have h1 : Summable (Set.indicator E (fun n : ℕ => (n:ℝ)⁻¹)) := summable_subtype_iff_indicator.mp hs
  have h2 := blocks_summable _ (fun n => Set.indicator_nonneg (fun n _ => by positivity) n) h1
  have h0 : ∀ j, 0 ≤ shellMass E j := fun j => by unfold shellMass; positivity
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (h0 j) (by positivity)) (fun j => ?_) h2
  rw [← shellMass_eq]
  exact div_le_self (h0 j) (one_le_pow₀ (by norm_num))

lemma block_cs (α : ℕ → ℝ) (E : Set ℕ) (hE : ∀ n, 0 < n → α n ≠ 0 → n ∈ E) (j : ℕ) :
    (∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), α n)^2 ≤
      (∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), (n:ℝ)^2 * α n^2) * (shellMass E j / 2^j) := by
  have h1 : ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), α n = ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), ((n:ℝ) * α n) * Set.indicator E (fun n : ℕ => (n:ℝ)⁻¹) n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := by omega
    by_cases h : α n = 0
    · simp [h]
    · rw [Set.indicator_of_mem (hE n hn0 h)]; field_simp
  rw [h1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h2 : ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), (Set.indicator E (fun n : ℕ => (n:ℝ)⁻¹) n)^2 ≤ shellMass E j / 2^j := by
    rw [shellMass_eq, Finset.sum_div]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := by omega
    have hn1 : (2:ℝ)^j ≤ n := by exact_mod_cast hn.1.le
    by_cases h : n ∈ E
    · rw [Set.indicator_of_mem h, sq, div_eq_mul_inv]
      gcongr
    · rw [Set.indicator_of_notMem h]; simp
  have h3 : ∀ n : ℕ, ((n:ℝ) * α n)^2 = (n:ℝ)^2 * α n^2 := fun n => by ring
  simp_rw [h3]
  gcongr

lemma shellMass_le (E : Set ℕ) (j : ℕ) : shellMass E j ≤ 1 := by
  rw [shellMass_eq]
  have : ∀ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), Set.indicator E (fun n : ℕ => (n:ℝ)⁻¹) n ≤ ((2:ℝ)^j)⁻¹ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : (2:ℝ)^j ≤ n := by exact_mod_cast hn.1.le
    by_cases h : n ∈ E
    · rw [Set.indicator_of_mem h]; gcongr
    · rw [Set.indicator_of_notMem h]; positivity
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, pow_succ]
  have : 2^j*2 - 2^j = 2^j := by omega
  rw [this]; push_cast
  rw [mul_inv_cancel₀ (by positivity)]

noncomputable def HH (α : ℕ → ℝ) (J : ℕ) : ℝ := ∑ n ∈ Finset.Ioc (α := ℕ) 0 (2^J), (n:ℝ)^2 * α n^2

lemma HH_succ (α : ℕ → ℝ) (J : ℕ) : HH α (J+1) = HH α J + ∑ n ∈ Finset.Ioc (α := ℕ) (2^J) (2^(J+1)), (n:ℝ)^2 * α n^2 := by
  unfold HH
  rw [Finset.sum_Ioc_consecutive _ (by positivity) (Nat.pow_le_pow_right (by norm_num) (by omega))]

lemma HH_nonneg (α : ℕ → ℝ) (J : ℕ) : 0 ≤ HH α J := by unfold HH; positivity

lemma HH_emp (α : ℕ → ℝ) (E : Set ℕ) (hE : ∀ n, 0 < n → α n ≠ 0 → n ∈ E) (J : ℕ) (h : ¬ (shell E J).Nonempty) :
    HH α (J+1) = HH α J := by
  rw [HH_succ, Finset.sum_eq_zero, add_zero]
  intro n hn
  rw [shell_empty_zero α E hE J h n hn]; simp

lemma density_part (α : ℕ → ℝ) (hα : ∀ n, 0 ≤ α n) (E : Set ℕ) (hE : ∀ n, 0 < n → α n ≠ 0 → n ∈ E)
    (hd : ∀ J, HH α (J+1) ≤ 64828 * HH α J) (hns : ¬ Summable α) : (1:ℝ)/16 < upperShellDensity E := by
  by_contra hcon
  push Not at hcon
  apply hns
  apply summable_of_blocks α hα
  have hpow : ∀ J, HH α J ≤ 64828^(occupiedCount E J) * HH α 0 := by
    intro J
    induction J with
    | zero => simp [occupiedCount]
    | succ J ih =>
      by_cases h : (shell E J).Nonempty
      · rw [(occ_succ E J).1 h, pow_succ]
        have := hd J
        nlinarith
      · rw [(occ_succ E J).2 h, HH_emp α E hE J h]; exact ih
  set κ : ℝ := (64828:ℝ)^((64:ℝ)/1023) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ2 : κ < 2 := by
    apply lt_of_pow_lt_pow_left₀ 1023 (by norm_num)
    have h1 : κ^1023 = (64828:ℝ)^64 := by
      rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      congr 1; norm_num
    have h2 : (2:ℝ)^1023 = (2^11)^93 := by rw [← pow_mul]
    rw [h1, h2]; norm_num
  have hev : ∀ᶠ j : ℕ in Filter.atTop, (occupiedCount E (j + 1) : ℝ) / ((j : ℝ) + 1) < 64/1023 := by
    apply Filter.eventually_lt_of_limsup_lt
    · unfold upperShellDensity at hcon
      exact lt_of_le_of_lt hcon (by norm_num)
    · apply Filter.isBoundedUnder_of
      refine ⟨1, fun j => ?_⟩
      rw [div_le_one (by positivity)]
      exact_mod_cast occ_le E (j+1)
  set q := √(κ/2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by rw [hq, Real.sqrt_lt' (by norm_num)]; linarith
  have hsum : Summable (fun j : ℕ => √(2 * HH α 0) * q * q^j) := (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [hev] with j hj
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun n _ => hα n))]
  apply le_of_sq_le_sq _ (by positivity)
  refine (block_cs α E hE j).trans ?_
  have h1 : ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), (n:ℝ)^2 * α n^2 ≤ HH α (j+1) := by
    rw [HH_succ]; linarith [HH_nonneg α j]
  have h2 : (64828:ℝ)^(occupiedCount E (j+1)) ≤ κ^(j+1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, hκ, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_lt_iff₀ (by positivity)] at hj
    push_cast; exact hj.le
  have h3 : HH α (j+1) ≤ κ^(j+1) * HH α 0 := (hpow (j+1)).trans (mul_le_mul_of_nonneg_right h2 (HH_nonneg α 0))
  have h4 : shellMass E j / 2^j ≤ 1/2^j := by gcongr; exact shellMass_le E j
  have h5 : 0 ≤ shellMass E j := by unfold shellMass; positivity
  calc _ ≤ (κ^(j+1) * HH α 0) * (1/2^j) := by
        apply mul_le_mul (h1.trans h3) h4 (by positivity)
        have := HH_nonneg α 0
        positivity
    _ = (√(2 * HH α 0) * q * q^j)^2 := by
        have e1 : √(2 * HH α 0)^2 = 2 * HH α 0 := Real.sq_sqrt (by linarith [HH_nonneg α 0])
        have e2 : q^2 = κ/2 := Real.sq_sqrt (by positivity)
        have : (√(2 * HH α 0) * q * q^j)^2 = √(2 * HH α 0)^2 * (q^2)^(j+1) := by ring
        rw [this, e1, e2, div_pow, pow_succ 2 j]; field_simp

lemma summable_h (α : ℕ → ℝ) (hA : Summable (fun n : ℕ => (n:ℝ) * α n^2)) : Summable (fun J => HH α J / 2^J) := by
  have h0 : ∀ J, 0 ≤ HH α J / 2^J := fun J => div_nonneg (HH_nonneg α J) (by positivity)
  have key : ∀ T, (∑ i ∈ Finset.range T, HH α i / 2^i)/2 + HH α T / 2^T ≤ HH α 0 + ∑ n ∈ Finset.Ioc (α := ℕ) 1 (2^T), (n:ℝ) * α n^2 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, HH_succ, ← Finset.sum_Ioc_consecutive _ (Nat.one_le_two_pow (n := T)) (Nat.pow_le_pow_right (by norm_num) (show T ≤ T+1 by omega))]
      have h1 : (∑ n ∈ Finset.Ioc (α := ℕ) (2^T) (2^(T+1)), (n:ℝ)^2 * α n^2) / 2^(T+1) ≤ ∑ n ∈ Finset.Ioc (α := ℕ) (2^T) (2^(T+1)), (n:ℝ) * α n^2 := by
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Ioc] at hn
        have hn1 : (n:ℝ) ≤ 2^(T+1) := by exact_mod_cast hn.2
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ (n:ℝ) * α n^2 := by positivity
        nlinarith
      have h2 : HH α T / 2^(T+1) = HH α T / 2^T / 2 := by rw [pow_succ]; field_simp
      rw [add_div, add_div (HH α T), h2]
      linarith
  apply summable_of_sum_range_le (c := 2 * (HH α 0 + ∑' n : ℕ, (n:ℝ) * α n^2)) h0
  intro T
  have h1 := key T
  have h2 := hA.sum_le_tsum (Finset.Ioc 1 (2^T)) (fun n _ => by positivity)
  have h3 := h0 T
  linarith

lemma weighted_part (α : ℕ → ℝ) (hα : ∀ n, 0 ≤ α n) (E : Set ℕ) (hE : ∀ n, 0 < n → α n ≠ 0 → n ∈ E)
    (hd : ∀ J, HH α (J+1) ≤ 64828 * HH α J) (hA : Summable (fun n : ℕ => (n:ℝ) * α n^2)) (hns : ¬ Summable α) :
    ¬ Summable (fun j : ℕ => shellMass E j / (2 : ℝ) ^ deficit E (j + 1)) := by
  classical
  intro hw
  apply hns
  apply summable_of_blocks α hα
  have hh := summable_h α hA
  have h0 : ∀ J, 0 ≤ HH α J / 2^J := fun J => div_nonneg (HH_nonneg α J) (by positivity)
  let G : ℕ → ℝ := fun J => 2^(deficit E J) * (HH α J / 2^J)
  have hG0 : ∀ J, 0 ≤ G J := fun J => mul_nonneg (by positivity) (h0 J)
  have hGe : ∀ J, ¬ (shell E J).Nonempty → G (J+1) ≤ G J := by
    intro J h
    simp only [G]
    rw [HH_emp α E hE J h]
    have h1 : (2:ℝ)^(deficit E (J+1)) ≤ 2^(deficit E J + 1) := pow_le_pow_right₀ (by norm_num) (deficit_emp E J h)
    calc _ ≤ (2:ℝ)^(deficit E J + 1) * (HH α J / 2^(J+1)) := mul_le_mul_of_nonneg_right h1 (div_nonneg (HH_nonneg α J) (by positivity))
      _ = _ := by rw [pow_succ, pow_succ]; field_simp
  have hGo : ∀ J, (shell E J).Nonempty → G (J+1) ≤ HH α (J+1) / 2^(J+1) + 64828/65536 * G J := by
    intro J h
    have h1 := deficit_occ E J h
    by_cases h2 : deficit E J ≤ 15
    · have h3 : deficit E (J+1) = 0 := by omega
      have := hG0 J
      have e : G (J+1) = HH α (J+1) / 2^(J+1) := by simp only [G]; rw [h3]; simp
      rw [e]; linarith
    · obtain ⟨d, hd'⟩ : ∃ d, deficit E J = d + 15 := ⟨deficit E J - 15, by omega⟩
      have h3 : (2:ℝ)^(deficit E (J+1)) ≤ 2^d := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 := h0 (J+1)
      have h5 : G (J+1) ≤ 2^d * (64828 * HH α J / 2^(J+1)) := by
        simp only [G]
        apply mul_le_mul h3 _ h4 (by positivity)
        gcongr; exact hd J
      have h6 : (2:ℝ)^d * (64828 * HH α J / 2^(J+1)) = 64828/65536 * G J := by
        simp only [G]; rw [hd', pow_add, pow_succ]; field_simp; ring
      linarith
  let g : ℕ → ℝ := fun J => if (shell E J).Nonempty then G J else 0
  have hg0 : ∀ J, 0 ≤ g J := fun J => by simp only [g]; split_ifs; exacts [hG0 J, le_rfl]
  have key : ∀ T, (1 - 64828/65536) * ∑ j ∈ Finset.range T, g j + G T ≤ G 0 + ∑ j ∈ Finset.range T, HH α (j+1) / 2^(j+1) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      by_cases h : (shell E T).Nonempty
      · have e : g T = G T := by simp only [g]; rw [if_pos h]
        have := hGo T h
        rw [e]; linarith
      · have e : g T = 0 := by simp only [g]; rw [if_neg h]
        have := hGe T h
        have := h0 (T+1)
        rw [e]; linarith
  have hh1 : Summable (fun j : ℕ => HH α (j+1) / 2^(j+1)) := (summable_nat_add_iff 1).mpr hh
  have hgs : Summable g := by
    apply summable_of_sum_range_le (c := (G 0 + ∑' j : ℕ, HH α (j+1) / 2^(j+1)) / (1 - 64828/65536)) hg0
    intro T
    rw [le_div_iff₀ (by norm_num)]
    have h1 := hh1.sum_le_tsum (Finset.range T) (fun j _ => h0 (j+1))
    have h2 := hG0 T
    have h3 := key T
    linarith
  refine Summable.of_nonneg_of_le (fun j => Finset.sum_nonneg (fun n _ => hα n)) (fun j => ?_) ((hh1.add hgs).add hw)
  have hS : 0 ≤ shellMass E j := by unfold shellMass; positivity
  have hS2 : 0 ≤ shellMass E j / 2^(deficit E (j+1)) := by positivity
  by_cases h : (shell E j).Nonempty
  · have e : g j = G j := by simp only [g]; rw [if_pos h]
    have h1 := hGo j h
    have h2 := hG0 j
    have h3 := block_cs α E hE j
    have h4 : ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), (n:ℝ)^2 * α n^2 ≤ HH α (j+1) := by
      rw [HH_succ]; linarith [HH_nonneg α j]
    have h5 : ∑ n ∈ Finset.Ioc (α := ℕ) (2^j) (2^(j+1)), α n ≤ G (j+1) + shellMass E j / 2^(deficit E (j+1)) := by
      apply le_of_sq_le_sq _ (add_nonneg (hG0 _) hS2)
      have h6 : HH α (j+1) * (shellMass E j / 2^j) = 2 * (G (j+1) * (shellMass E j / 2^(deficit E (j+1)))) := by
        simp only [G]; rw [pow_succ]; field_simp
      have h7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ shellMass E j / 2^j by positivity)
      nlinarith [sq_nonneg (G (j+1)), sq_nonneg (shellMass E j / 2^(deficit E (j+1)))]
    rw [e]; linarith
  · rw [Finset.sum_eq_zero (shell_empty_zero α E hE j h)]
    have := h0 (j+1)
    have := hg0 j
    positivity

lemma parseval (c : ℕ → ℂ) (r : ℝ) (hr : 0 ≤ r) (hc : Summable (fun n => ‖c n‖ * r^n)) :
    HasSum (fun n => ‖c n‖^2 * r^(2*n)) (Real.circleAverage (fun z => ‖∑' n, c n * z^n‖^2) 0 r) := by
  have hnn : ∀ n, 0 ≤ ‖c n‖ * r^n := fun n => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have h1 : ∀ N, ∑ n ∈ Finset.range N, ‖c n‖^2 * r^(2*n) =
      Real.circleAverage (fun z => ‖∑ n ∈ Finset.range N, c n * z^n‖^2) 0 r := by
    intro N
    let p : Polynomial ℂ := ∑ n ∈ Finset.range N, Polynomial.C (c n * (r:ℂ)^n) * Polynomial.X^n
    have hp := Polynomial.sum_sq_norm_coeff_eq_circleAverage p
    have hcoef : ∀ i, p.coeff i = if i < N then c i * (r:ℂ)^i else 0 := by
      intro i
      simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      simp
    have h2 : ∑ i ∈ p.support, ‖p.coeff i‖^2 = ∑ n ∈ Finset.range N, ‖c n‖^2 * r^(2*n) := by
      rw [Finset.sum_subset (s₂ := Finset.range N)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hcoef, if_pos (Finset.mem_range.mp hi), norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
        ring
      · intro i hi
        rw [Polynomial.mem_support_iff, hcoef] at hi
        by_contra h
        rw [Finset.mem_range] at h
        rw [if_neg h] at hi; exact hi rfl
      · intro i _ hi
        rw [Polynomial.notMem_support_iff] at hi
        rw [hi]; simp
    rw [← h2, hp, Real.circleAverage_def, Real.circleAverage_def]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [p, circleMap_zero, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    congr 2
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  simp_rw [h1, Real.circleAverage_def]
  apply Filter.Tendsto.const_smul
  have hzn : ∀ θ : ℝ, ∀ n, ‖c n * (circleMap 0 r θ)^n‖ = ‖c n‖ * r^n := by
    intro θ n
    rw [norm_mul, norm_pow, circleMap_zero, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr, mul_one]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (∑' n, ‖c n‖ * r^n)^2)
  · refine Filter.Eventually.of_forall (fun N => ?_)
    apply Continuous.aestronglyMeasurable
    fun_prop
  · refine Filter.Eventually.of_forall (fun N => MeasureTheory.ae_of_all _ (fun θ _ => ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    simp_rw [hzn]
    exact hc.sum_le_tsum _ (fun n _ => hnn n)
  · exact intervalIntegrable_const
  · refine MeasureTheory.ae_of_all _ (fun θ _ => ?_)
    have : Summable (fun n => c n * (circleMap 0 r θ)^n) := by
      apply Summable.of_norm
      simp_rw [hzn]; exact hc
    exact (this.hasSum.tendsto_sum_nat.norm).pow 2

open MeasureTheory in
lemma polar_lb (u : ℂ → ℝ) (hu : Measurable u) (hu0 : ∀ z, 0 ≤ u z) (φ : ℝ → ℝ) (ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hc : ∀ r ∈ Set.Ioo ρ R, Continuous (fun θ : ℝ => u (circleMap 0 r θ)))
    (hφ0 : ∀ r ∈ Set.Ioo ρ R, 0 ≤ φ r) (hφi : IntervalIntegrable (fun r => r * φ r) volume ρ R)
    (hφ : ∀ r ∈ Set.Ioo ρ R, φ r ≤ Real.circleAverage u 0 r) :
    ENNReal.ofReal (2 * Real.pi * ∫ r in ρ..R, r * φ r) ≤ ∫⁻ z in {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R}, ENNReal.ofReal (u z) := by
  have hA : MeasurableSet {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R} :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet
  rw [← lintegral_indicator hA, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • ({z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R}.indicator (fun z => ENNReal.ofReal (u z)) (Complex.polarCoord.symm p))) := by
    simp_rw [Complex.polarCoord_symm_apply, smul_eq_mul]
    apply Measurable.mul (by fun_prop)
    apply (Measurable.indicator (by fun_prop) hA).comp
    fun_prop
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable]
  have hsub : Set.Ioo ρ R ⊆ Set.Ioi 0 := fun r hr => lt_of_le_of_lt hρ hr.1
  refine le_trans ?_ (lintegral_mono_set hsub)
  have hstep : ∀ r ∈ Set.Ioo ρ R, ENNReal.ofReal (2 * Real.pi * (r * φ r)) ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal r • ({z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R}.indicator (fun z => ENNReal.ofReal (u z)) (Complex.polarCoord.symm (r, θ))) := by
    intro r hr
    have hr0 : 0 < r := hsub hr
    have e1 : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
      intro θ
      rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
      push_cast; ring
    have e2 : ∀ θ : ℝ, circleMap 0 r θ ∈ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R} := by
      intro θ
      have : ‖circleMap 0 r θ‖ = r := by rw [circleMap_zero, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_one]
      show ρ < ‖circleMap 0 r θ‖ ∧ ‖circleMap 0 r θ‖ < R
      rw [this]; exact hr
    simp_rw [e1, Set.indicator_of_mem (e2 _), smul_eq_mul]
    rw [lintegral_const_mul _ (by have := (hc r hr).measurable; fun_prop)]
    have hint : IntegrableOn (fun θ : ℝ => u (circleMap 0 r θ)) (Set.Ioo (-Real.pi) Real.pi) :=
      ((hc r hr).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun θ => hu0 _)), ← ENNReal.ofReal_mul hr0.le]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hφ r hr
    rw [Real.circleAverage_def, smul_eq_mul] at h1
    have h2 : ∫ θ in (0:ℝ)..2*Real.pi, u (circleMap 0 r θ) = ∫ θ in Set.Ioo (-Real.pi) Real.pi, u (circleMap 0 r θ) := by
      have hper : Function.Periodic (fun θ : ℝ => u (circleMap 0 r θ)) (2*Real.pi) := by
        intro θ
        show u (circleMap 0 r (θ + 2*Real.pi)) = u (circleMap 0 r θ)
        rw [periodic_circleMap 0 r θ]
      have := hper.intervalIntegral_add_eq 0 (-Real.pi)
      rw [zero_add] at this
      rw [this, show -Real.pi + 2*Real.pi = Real.pi by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    rw [h2] at h1
    have h3 : 2 * Real.pi * φ r ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi, u (circleMap 0 r θ) := by
      have hp := Real.pi_pos
      calc _ ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, u (circleMap 0 r θ)) := by gcongr
        _ = _ := by field_simp
    nlinarith
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo hstep)
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  · apply Integrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le] at hφi
    exact hφi
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ (fun r hr => ?_)
    have := hφ0 r hr
    have := hsub hr
    have : 0 < r := this
    have := Real.pi_pos
    show 0 ≤ 2 * Real.pi * (r * φ r)
    positivity

open MeasureTheory in
lemma area_le (F : ℂ → ℂ) (A S : Set ℂ) (hA : IsOpen A) (hF : DifferentiableOn ℂ F A) (hi : Set.InjOn F A)
    (hS : Set.MapsTo F A S) : ∫⁻ z in A, ENNReal.ofReal (‖deriv F z‖^2) ≤ volume S := by
  have hd : ∀ z ∈ A, HasFDerivWithinAt F ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ) A z := by
    intro z hz
    have h := (hF.differentiableAt (hA.mem_nhds hz)).hasDerivAt
    exact (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h := lintegral_abs_det_fderiv_eq_addHaar_image volume hA.measurableSet hd hi
  have hdet : ∀ w : ℂ, |((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det| = ‖w‖^2 := by
    intro w
    have : ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = ‖w‖^2 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.sq_norm, Complex.normSq_apply]
    rw [this, abs_of_nonneg (by positivity)]
  simp_rw [hdet] at h
  rw [h]
  exact measure_mono hS.image_subset

lemma ext_preconn (T : ℝ) (hT: 0 < T): IsPreconnected {w : ℂ | T < ‖w‖} := by
  have h : {w : ℂ | T < ‖w‖} = (fun p : ℝ × ℝ => ((Real.exp p.1 : ℝ):ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ioi (Real.log T) ×ˢ Set.univ) := by
    ext w
    constructor
    · intro hw
      have hw' : T < ‖w‖ := hw
      refine ⟨(Real.log ‖w‖, w.arg), ⟨Real.log_lt_log hT hw', trivial⟩, ?_⟩
      show ((Real.exp (Real.log ‖w‖) : ℝ):ℂ) * Complex.exp (w.arg * Complex.I) = w
      rw [Real.exp_log (hT.trans hw')]
      exact Complex.norm_mul_exp_arg_mul_I w
    · rintro ⟨p, ⟨hp, _⟩, rfl⟩
      show T < ‖_‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
      exact (Real.log_lt_iff_lt_exp hT).mp hp
  rw [h]
  apply IsPreconnected.image
  · exact (isPreconnected_Ioi).prod isPreconnected_univ
  · fun_prop

noncomputable def LL (γ : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun w := w - γ * (starRingEnd ℂ) w
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

lemma LL_apply (γ w : ℂ) : LL γ w = w - γ * (starRingEnd ℂ) w := rfl

lemma LL_det (γ : ℂ) : LinearMap.det (LL γ) = 1 - ‖γ‖^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, LL_apply, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma U_preconn (γ : ℂ) (hγ : ‖γ‖ < 1) (T : ℝ) (hT : 0 < T) : IsPreconnected {w : ℂ | T < ‖LL γ w‖} := by
  have hne : (1 - γ * (starRingEnd ℂ) γ) ≠ 0 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : (1 - ‖γ‖^2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg γ]
    exact_mod_cast this
  have hne2 : (1 - (starRingEnd ℂ) γ * γ) ≠ 0 := by rwa [mul_comm]
  have h : {w : ℂ | T < ‖LL γ w‖} = (fun y : ℂ => (y + γ * (starRingEnd ℂ) y) / (1 - γ * (starRingEnd ℂ) γ)) '' {w : ℂ | T < ‖w‖} := by
    ext w
    constructor
    · intro hw
      refine ⟨LL γ w, hw, ?_⟩
      simp only [LL_apply, map_sub, map_mul, Complex.conj_conj]
      field_simp; ring
    · rintro ⟨y, hy, rfl⟩
      have : LL γ ((y + γ * (starRingEnd ℂ) y) / (1 - γ * (starRingEnd ℂ) γ)) = y := by
        simp only [LL_apply, map_div₀, map_add, map_sub, map_mul, Complex.conj_conj, map_one]
        rw [mul_comm ((starRingEnd ℂ) γ) γ]
        field_simp; ring
      show T < ‖LL γ _‖
      rw [this]; exact hy
  rw [h]
  apply (ext_preconn T hT).image
  apply Continuous.continuousOn
  have := Complex.continuous_conj
  fun_prop

/-- containment: outer image lies in the small region -/
lemma containment (s : ℂ → ℂ) (hs : DifferentiableOn ℂ s (Metric.ball 0 1)) (h0 : s 0 = 1)
    (hinj : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → ‖z‖ < 1 → ‖w‖ < 1 → s (z^2) / z = s (w^2) / w → z = w)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (γ : ℂ) (hγ : ‖γ‖ < 1) (T : ℝ) (hT : 0 < T)
    (hbd : ∀ z : ℂ, ‖z‖ = ρ → ‖LL γ (s (z^2) / z)‖ ≤ T) (z : ℂ) (hz : ρ < ‖z‖) (hz1 : ‖z‖ < 1) :
    ‖LL γ (s (z^2) / z)‖ ≤ T := by
  by_contra hcon
  push Not at hcon
  set F : ℂ → ℂ := fun z => s (z^2) / z with hF
  have hsq : ∀ z : ℂ, ‖z‖ < 1 → z^2 ∈ Metric.ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by norm_num)
  have hsc : ∀ z : ℂ, ‖z‖ < 1 → ContinuousAt (fun z => s (z^2)) z := by
    intro z hz
    have h1 := (hs.differentiableAt (Metric.isOpen_ball.mem_nhds (hsq z hz))).continuousAt
    exact ContinuousAt.comp (f := fun z : ℂ => z^2) (g := s) h1 (by fun_prop)
  let A : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < ρ}
  have hAo : IsOpen A := (isOpen_ne).inter (isOpen_lt continuous_norm continuous_const)
  let D : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < 1}
  have hDo : IsOpen D := (isOpen_ne).inter (isOpen_lt continuous_norm continuous_const)
  have hFd : DifferentiableOn ℂ F D := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have h1 := (hs.differentiableAt (Metric.isOpen_ball.mem_nhds (hsq z hz.2)))
    have h2 : DifferentiableAt ℂ (fun z => s (z^2)) z := DifferentiableAt.comp (f := fun z : ℂ => z^2) (g := s) z h1 (by fun_prop)
    exact h2.div differentiableAt_id hz.1
  have hopen : IsOpen (F '' A) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hzD : z ∈ D := ⟨hz.1, hz.2.trans hρ1⟩
    have han : AnalyticAt ℂ F z := hFd.analyticAt (hDo.mem_nhds hzD)
    rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      have h2 : ∀ᶠ w in nhds z, w = z := by
        filter_upwards [h, hDo.mem_nhds hzD] with w hw hwD
        exact hinj w z hwD.1 hzD.1 hwD.2 hzD.2 hw
      have h3 : (nhdsWithin z {z}ᶜ).NeBot := inferInstance
      have h4 : ∀ᶠ w in nhdsWithin z {z}ᶜ, False := by
        filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw2
        exact hw2 hw
      exact h4.exists.elim (fun _ h => h)
    · exact h (Filter.image_mem_map (hAo.mem_nhds hz))
  have hsub : {w : ℂ | T < ‖LL γ w‖} ⊆ F '' A := by
    apply (U_preconn γ hγ T hT).subset_of_closure_inter_subset hopen
    · -- nonempty
      have h1 : ∀ᶠ z in nhds (0:ℂ), 1/2 < ‖s (z^2)‖ := by
        have : Filter.Tendsto (fun z => ‖s (z^2)‖) (nhds 0) (nhds 1) := by
          have := (hsc 0 (by simp)).norm.tendsto
          simpa [h0] using this
        exact this.eventually (lt_mem_nhds (by norm_num))
      have hδ : 0 < min ρ ((1 - ‖γ‖)/(2*T)) := lt_min hρ (div_pos (by linarith) (by linarith))
      have h2 : ∀ᶠ z in nhds (0:ℂ), ‖z‖ < min ρ ((1 - ‖γ‖)/(2*T)) := by
        have := Metric.ball_mem_nhds (0:ℂ) hδ
        filter_upwards [this] with z hz
        simpa using hz
      have h3 : ∀ᶠ z in nhdsWithin (0:ℂ) {0}ᶜ, z ≠ 0 := self_mem_nhdsWithin
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and h3).exists
      refine ⟨F z, ?_, z, ⟨hz3, hz2.trans_le (min_le_left _ _)⟩, rfl⟩
      show T < ‖LL γ (F z)‖
      have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz3
      have h4 : ‖F z‖ - ‖γ‖ * ‖F z‖ ≤ ‖LL γ (F z)‖ := by
        rw [LL_apply]
        have := norm_sub_norm_le (F z) (γ * (starRingEnd ℂ) (F z))
        rwa [norm_mul, Complex.norm_conj] at this
      have h5 : ‖F z‖ = ‖s (z^2)‖ / ‖z‖ := by simp only [hF, norm_div]
      have h6 := hz2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at h6
      have h7 : T < (1 - ‖γ‖) * (‖s (z^2)‖ / ‖z‖) := by
        rw [← mul_div_assoc, lt_div_iff₀ hz0]
        nlinarith
      rw [h5] at h4
      linarith
    · rintro w ⟨hw, hwU⟩
      obtain ⟨y, hy, hyw⟩ := mem_closure_iff_seq_limit.mp hw
      choose x hxA hxy using hy
      have hcpt : IsCompact (Metric.closedBall (0:ℂ) ρ) := isCompact_closedBall _ _
      obtain ⟨z', hz', φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := x) (fun n => by simpa using (hxA n).2.le)
      have hz'1 : ‖z'‖ ≤ ρ := by simpa using hz'
      have hl1 : Filter.Tendsto (fun n => y (φ n) * x (φ n)) Filter.atTop (nhds (w * z')) :=
        (hyw.comp hφ.tendsto_atTop).mul hlim
      have hl2 : Filter.Tendsto (fun n => s ((x (φ n))^2)) Filter.atTop (nhds (s (z'^2))) :=
        (hsc z' (hz'1.trans_lt hρ1)).tendsto.comp hlim
      have he : (fun n => y (φ n) * x (φ n)) = (fun n => s ((x (φ n))^2)) := by
        funext n
        rw [← hxy (φ n)]
        simp only [hF]
        have := (hxA (φ n)).1
        field_simp
      rw [he] at hl1
      have heq := tendsto_nhds_unique hl1 hl2
      have hz0 : z' ≠ 0 := by
        intro h
        rw [h] at heq; simp [h0] at heq
      have hFz : F z' = w := by
        simp only [hF]; rw [← heq]; field_simp
      refine ⟨z', ⟨hz0, lt_of_le_of_ne hz'1 (fun h => ?_)⟩, hFz⟩
      have h8 : ‖LL γ (F z')‖ ≤ T := hbd z' h
      rw [hFz] at h8
      exact absurd hwU (not_lt.mpr h8)
  obtain ⟨z', hz', he⟩ := hsub hcon
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
  have := hinj z' z hz'.1 hz0 (hz'.2.trans hρ1) hz1 he
  rw [this] at hz'
  exact absurd hz'.2 (not_lt.mpr hz.le)

lemma avg_lb (v : ℂ → ℂ) (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (r^4)⁻¹ + ‖v 0‖^2 ≤ Real.circleAverage (fun z => ‖v z - 1/z^2‖^2) 0 r := by
  set β := v 0 with hβ
  let P : ℂ → ℂ := fun z => v z * (2 * (starRingEnd ℂ) β - 2 * z^2 / (r:ℂ)^4)
  have hcb : Metric.closedBall (0:ℂ) |r| ⊆ Metric.ball 0 1 := by
    rw [abs_of_pos hr]; exact Metric.closedBall_subset_ball hr1
  have hPd : DifferentiableOn ℂ P (Metric.ball 0 1) := by
    apply hv.mul; fun_prop
  have hPavg : Real.circleAverage P 0 r = 2 * (‖β‖^2 : ℝ) := by
    have h1 : DiffContOnCl ℂ P (Metric.ball 0 |r|) := hPd.diffContOnCl_ball hcb
    rw [h1.circleAverage]
    simp only [P, ← hβ]
    have := Complex.mul_conj β
    rw [Complex.normSq_eq_norm_sq] at this
    rw [← this]; simp; ring
  have hnz : ∀ z ∈ Metric.sphere (0:ℂ) |r|, ‖z‖ = r := by
    intro z hz; rw [abs_of_pos hr] at hz; simpa using hz
  have hsph : Metric.sphere (0:ℂ) |r| ⊆ Metric.ball 0 1 := Metric.sphere_subset_closedBall.trans hcb
  have hPi : CircleIntegrable P 0 r := (hPd.continuousOn.mono hsph).circleIntegrable'
  have hre : Real.circleAverage (fun z => (P z).re) 0 r = 2 * ‖β‖^2 := by
    have := Complex.reCLM.circleAverage_comp_comm hPi
    rw [hPavg] at this
    have h2 : (⇑Complex.reCLM ∘ P) = fun z => (P z).re := rfl
    rw [h2] at this
    rw [this]
    simp [← Complex.ofReal_pow]
  have hrei : CircleIntegrable (fun z => (P z).re) 0 r :=
    (Complex.continuous_re.comp_continuousOn (hPd.continuousOn.mono hsph)).circleIntegrable'
  have hci : CircleIntegrable (fun _ : ℂ => (r^4)⁻¹ - ‖β‖^2) 0 r := continuousOn_const.circleIntegrable'
  have hFi : CircleIntegrable (fun z => ‖v z - 1/z^2‖^2) 0 r := by
    apply ContinuousOn.circleIntegrable'
    apply ContinuousOn.pow
    apply ContinuousOn.norm
    apply (hv.continuousOn.mono hsph).sub
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro z hz h
    have := hnz z hz
    have h0 : z = 0 := by simpa using h
    rw [h0] at this; simp at this; linarith
  have hsum := Real.circleAverage_add hci hrei
  have hmono := Real.circleAverage_mono (hci.add hrei) hFi (fun z hz => ?_)
  · rw [hsum, hre, Real.circleAverage_const] at hmono
    linarith
  · have hz1 := hnz z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz1; simp at hz1; linarith
    have hinv : (1:ℂ)/z^2 = ((starRingEnd ℂ) z)^2 / (r:ℂ)^4 := by
      have h1 : z * (starRingEnd ℂ) z = (r:ℂ)^2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; push_cast; ring
      have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [div_eq_div_iff (pow_ne_zero _ hz0) (pow_ne_zero _ hrc)]
      calc (1:ℂ) * (r:ℂ)^4 = ((r:ℂ)^2)^2 := by ring
        _ = _ := by rw [← h1]; ring
    have hn4 : Complex.normSq (1/z^2) = (r^4)⁻¹ := by
      rw [Complex.normSq_eq_norm_sq, norm_div, norm_pow, hz1]; simp; ring
    show ((r^4)⁻¹ - ‖β‖^2) + (P z).re ≤ ‖v z - 1/z^2‖^2
    rw [← Complex.normSq_eq_norm_sq (v z - 1/z^2), Complex.normSq_sub, hn4]
    have e1 : (P z).re = 2 * (v z * (starRingEnd ℂ) β).re - 2 * (v z * (starRingEnd ℂ) (1/z^2)).re := by
      have : P z = 2 * (v z * (starRingEnd ℂ) β) - 2 * (v z * (starRingEnd ℂ) (1/z^2)) := by
        rw [hinv]; simp only [P, map_div₀, map_pow, Complex.conj_conj, Complex.conj_ofReal]; ring
      rw [this]; simp
    have e2 : 0 ≤ Complex.normSq (v z - β) := Complex.normSq_nonneg _
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq β] at e2
    rw [e1]
    linarith

lemma bieb_area (s : ℂ → ℂ) (hs : DifferentiableOn ℂ s (Metric.ball 0 1)) (h0 : s 0 = 1)
    (hinj : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → ‖z‖ < 1 → ‖w‖ < 1 → s (z^2) / z = s (w^2) / w → z = w) :
    ‖deriv s 0‖ ≤ 1 := by
  set β := deriv s 0 with hβ
  have hb0 : Metric.ball (0:ℂ) 1 ∈ nhds 0 := Metric.ball_mem_nhds _ one_pos
  let d := dslope s 0
  let k := dslope d 0
  have hd : DifferentiableOn ℂ d (Metric.ball 0 1) := (Complex.differentiableOn_dslope hb0).mpr hs
  have hk : DifferentiableOn ℂ k (Metric.ball 0 1) := (Complex.differentiableOn_dslope hb0).mpr hd
  have hsk : ∀ ζ, s ζ = 1 + β * ζ + ζ^2 * k ζ := by
    intro ζ
    have h1 := sub_smul_dslope s 0 ζ
    have h2 := sub_smul_dslope d 0 ζ
    have h3 : d 0 = β := dslope_same s 0
    rw [h3] at h2
    rw [h0] at h1
    simp only [sub_zero, smul_eq_mul] at h1 h2
    have h1' : ζ * d ζ = s ζ - 1 := h1
    have h2' : ζ * k ζ = d ζ - β := h2
    linear_combination -h1' - ζ * h2'
  have hsq : ∀ z ∈ Metric.ball (0:ℂ) 1, z^2 ∈ Metric.ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by norm_num)
  let V : ℂ → ℂ := fun z => β * z + z^3 * k (z^2)
  have hk2 : DifferentiableOn ℂ (fun z => k (z^2)) (Metric.ball 0 1) :=
    DifferentiableOn.comp (g := k) (f := fun z : ℂ => z^2) hk (by fun_prop) hsq
  have hV : DifferentiableOn ℂ V (Metric.ball 0 1) := by
    apply DifferentiableOn.add (by fun_prop)
    exact DifferentiableOn.mul (by fun_prop) hk2
  have hv : DifferentiableOn ℂ (deriv V) (Metric.ball 0 1) := hV.deriv Metric.isOpen_ball
  have hv0 : deriv V 0 = β := by
    have h1 : HasDerivAt (fun z => k (z^2)) (deriv (fun z => k (z^2)) 0) 0 := (hk2.differentiableAt hb0).hasDerivAt
    have h2 : HasDerivAt V (β * 1 + ((3:ℕ) * (0:ℂ)^(3-1) * 1 * k (0^2) + (0:ℂ)^3 * deriv (fun z => k (z^2)) 0)) 0 :=
      ((hasDerivAt_id (0:ℂ)).const_mul β).add (((hasDerivAt_id (0:ℂ)).pow 3).mul h1)
    rw [h2.deriv]; simp
  let F : ℂ → ℂ := fun z => s (z^2) / z
  have hFV : ∀ z, z ≠ 0 → F z = z⁻¹ + V z := by
    intro z hz
    simp only [F, V, hsk (z^2)]; field_simp; ring
  have hFderiv : ∀ z, z ≠ 0 → ‖z‖ < 1 → HasDerivAt F (deriv V z - 1/z^2) z := by
    intro z hz hz1
    have h1 : HasDerivAt V (deriv V z) z := (hV.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hz1))).hasDerivAt
    have h2 := (hasDerivAt_inv hz).add h1
    have h3 : F =ᶠ[nhds z] (fun z => z⁻¹) + V := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact hFV w hw
    refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
    rw [one_div]; ring
  -- bound for k
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn (hk.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  -- main inequality
  have main : ∀ R, 1/2 < R → R < 1 → ∀ ρ, 0 < ρ → ρ < 1/2 → ‖β‖ * ρ^2 < 1 →
      (‖β‖^2 * R^2 - (R^2)⁻¹) * (1 - ‖β‖^2 * ρ^4) ≤ ‖β‖^2 * ρ^2 + ‖β‖^2 * ρ^2 * (1 - ‖β‖^2 * ρ^4) + 4 * C * ρ^2 + 4 * C^2 * ρ^6 := by
    intro R hR hR1 ρ hρ hρ1 hsmall
    set γ : ℂ := β * (ρ:ℂ)^2 with hγdef
    have hγn : ‖γ‖ = ‖β‖ * ρ^2 := by
      rw [hγdef, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hγ : ‖γ‖ < 1 := by rw [hγn]; exact hsmall
    set T := 1/ρ + 2 * C * ρ^3 with hTdef
    have hT : 0 < T := by positivity
    have hbd : ∀ z : ℂ, ‖z‖ = ρ → ‖LL γ (s (z^2) / z)‖ ≤ T := by
      intro z hz
      have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
      have h1 : z * (starRingEnd ℂ) z = (ρ:ℂ)^2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; push_cast; ring
      have hcz0 : (starRingEnd ℂ) z ≠ 0 := by simpa using hz0
      set e := z^3 * k (z^2) with he
      have hen : ‖e‖ ≤ C * ρ^3 := by
        rw [he, norm_mul, norm_pow, hz, mul_comm]
        gcongr
        apply hC
        rw [mem_closedBall_zero_iff, norm_pow, hz]; nlinarith
      have h2 : LL γ (s (z^2)/z) = (1 - γ * (starRingEnd ℂ) γ) / z + (e - γ * (starRingEnd ℂ) e) := by
        have h3 : s (z^2)/z = z⁻¹ + β * z + e := by
          have := hFV z hz0
          simp only [F, V] at this; rw [this]; ring
        rw [h3, LL_apply]
        simp only [map_add, map_mul, map_inv₀, hγdef, map_pow, Complex.conj_ofReal]
        rw [← h1]
        field_simp
        ring
      rw [h2]
      have h4 : ‖(1 - γ * (starRingEnd ℂ) γ) / z‖ ≤ 1/ρ := by
        rw [norm_div, hz]
        gcongr
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have : (1 - ((‖γ‖^2:ℝ):ℂ)) = ((1 - ‖γ‖^2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg γ])]
        nlinarith [norm_nonneg γ]
      have h5 : ‖e - γ * (starRingEnd ℂ) e‖ ≤ 2 * C * ρ^3 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul γ, Complex.norm_conj]
        nlinarith [norm_nonneg e, norm_nonneg γ]
      exact (norm_add_le _ _).trans (add_le_add h4 h5)
    have hcont := containment s hs h0 hinj ρ hρ (by linarith) γ hγ T hT hbd
    let A : Set ℂ := {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < R}
    have hAne : ∀ z ∈ A, z ≠ 0 := by
      intro z hz h
      have := hz.1; rw [h] at this; simp at this; linarith
    have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hFA : DifferentiableOn ℂ F A := fun z hz => (hFderiv z (hAne z hz) (hz.2.trans hR1)).differentiableAt.differentiableWithinAt
    have harea := area_le F A (LL γ ⁻¹' (Metric.closedBall 0 T)) hAo hFA
      (fun z hz w hw h => hinj z w (hAne z hz) (hAne w hw) (hz.2.trans hR1) (hw.2.trans hR1) h)
      (fun z hz => by
        show LL γ (F z) ∈ Metric.closedBall 0 T
        rw [mem_closedBall_zero_iff]
        exact hcont z hz.1 (hz.2.trans hR1))
    have hdetpos : 0 < 1 - ‖γ‖^2 := by nlinarith [norm_nonneg γ]
    rw [MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [LL_det]; exact hdetpos.ne'), Complex.volume_closedBall, LL_det] at harea
    have hlow := polar_lb (fun z => ‖deriv F z‖^2) ((measurable_deriv F).norm.pow_const 2) (fun z => by positivity)
      (fun r => (r^4)⁻¹ + ‖β‖^2) ρ R hρ.le (by linarith)
      (by
        intro r hr
        have hr0 : 0 < r := hρ.trans hr.1
        have hr1 : r < 1 := hr.2.trans hR1
        have hnn : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := by intro θ; simp [abs_of_pos hr0]
        have : (fun θ : ℝ => ‖deriv F (circleMap 0 r θ)‖^2) = fun θ : ℝ => ‖deriv V (circleMap 0 r θ) - 1/(circleMap 0 r θ)^2‖^2 := by
          funext θ
          rw [(hFderiv _ (by rw [← norm_pos_iff, hnn]; exact hr0) (by rw [hnn]; exact hr1)).deriv]
        rw [this]
        have hc1 : Continuous (fun θ : ℝ => deriv V (circleMap 0 r θ)) := by
          apply hv.continuousOn.comp_continuous (continuous_circleMap 0 r)
          intro θ; rw [mem_ball_zero_iff, hnn]; exact hr1
        have hc2 : Continuous (fun θ : ℝ => 1/(circleMap 0 r θ)^2) := by
          apply continuous_const.div ((continuous_circleMap 0 r).pow 2)
          intro θ; apply pow_ne_zero; rw [← norm_pos_iff, hnn]; exact hr0
        exact ((hc1.sub hc2).norm).pow 2)
      (fun r hr => by have : 0 < r := hρ.trans hr.1
                      positivity)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)]
        apply continuousOn_id.mul
        apply ContinuousOn.add _ continuousOn_const
        apply ContinuousOn.inv₀ (by fun_prop)
        intro r hr
        have : 0 < r := hρ.trans_le hr.1
        positivity)
      (by
        intro r hr
        have hr0 : 0 < r := hρ.trans hr.1
        have hr1 : r < 1 := hr.2.trans hR1
        have h := avg_lb (deriv V) hv r hr0 hr1
        rw [hv0] at h
        refine h.trans (le_of_eq ?_)
        apply Real.circleAverage_congr_sphere
        intro z hz
        rw [abs_of_pos hr0] at hz
        have hz' : ‖z‖ = r := by simpa using hz
        show ‖deriv V z - 1/z^2‖^2 = ‖deriv F z‖^2
        rw [(hFderiv z (by rw [← norm_pos_iff, hz']; exact hr0) (by rw [hz']; exact hr1)).deriv])
    have hint : ∫ r in ρ..R, r * ((r^4)⁻¹ + ‖β‖^2) = (-(R^2)⁻¹/2 + ‖β‖^2 * R^2/2) - (-(ρ^2)⁻¹/2 + ‖β‖^2 * ρ^2/2) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -(r^2)⁻¹/2 + ‖β‖^2 * r^2/2)
      · intro r hr
        rw [Set.uIcc_of_le (by linarith)] at hr
        have hr0 : 0 < r := hρ.trans_le hr.1
        have h1 := ((((hasDerivAt_id r).pow 2).inv (by simp; positivity)).neg.div_const 2).add ((((hasDerivAt_id r).pow 2).const_mul (‖β‖^2)).div_const 2)
        refine HasDerivAt.congr_deriv h1 ?_
        simp only [id, Pi.pow_apply]
        field_simp
        ring_nf
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)]
        apply continuousOn_id.mul
        apply ContinuousOn.add _ continuousOn_const
        apply ContinuousOn.inv₀ (by fun_prop)
        intro r hr
        have : 0 < r := hρ.trans_le hr.1
        positivity
    have hall := hlow.trans harea
    rw [hint, ← ENNReal.ofReal_pow hT.le] at hall
    have hpi : ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hpi, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), abs_of_pos (by positivity)] at hall
    have hpp := Real.pi_pos
    have h9 : ((ρ^2)⁻¹ - (R^2)⁻¹ + ‖β‖^2 * R^2 - ‖β‖^2 * ρ^2) * (1 - ‖γ‖^2) ≤ T^2 := by
      have h10 : Real.pi * ((ρ^2)⁻¹ - (R^2)⁻¹ + ‖β‖^2 * R^2 - ‖β‖^2 * ρ^2) ≤ Real.pi * ((1 - ‖γ‖^2)⁻¹ * T^2) := by
        linarith
      have h11 := le_of_mul_le_mul_left h10 hpp
      rw [inv_mul_eq_div, le_div_iff₀ hdetpos] at h11
      exact h11
    rw [hγn] at h9
    have h12 : T^2 = (ρ^2)⁻¹ + 4 * C * ρ^2 + 4 * C^2 * ρ^6 := by rw [hTdef]; field_simp; ring
    have h13 : (ρ^2)⁻¹ * (‖β‖^2 * ρ^4) = ‖β‖^2 * ρ^2 := by field_simp
    rw [h12] at h9
    have h14 : ((ρ^2)⁻¹ - (R^2)⁻¹ + ‖β‖^2 * R^2 - ‖β‖^2 * ρ^2) * (1 - (‖β‖*ρ^2)^2) = (ρ^2)⁻¹ - (ρ^2)⁻¹ * (‖β‖^2 * ρ^4) + (‖β‖^2 * R^2 - (R^2)⁻¹) * (1 - ‖β‖^2 * ρ^4) - ‖β‖^2 * ρ^2 * (1 - ‖β‖^2 * ρ^4) := by ring
    rw [h14, h13] at h9
    linarith
  have step : ∀ R, 1/2 < R → R < 1 → ‖β‖^2 * R^2 - (R^2)⁻¹ ≤ 0 := by
    intro R hR hR1
    have hl : Filter.Tendsto (fun ρ : ℝ => (‖β‖^2 * R^2 - (R^2)⁻¹) * (1 - ‖β‖^2 * ρ^4)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((‖β‖^2 * R^2 - (R^2)⁻¹) * (1 - ‖β‖^2 * 0^4))) := by
      apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Continuous.tendsto (f := fun ρ : ℝ => (‖β‖^2 * R^2 - (R^2)⁻¹) * (1 - ‖β‖^2 * ρ^4))
      fun_prop
    have hr : Filter.Tendsto (fun ρ : ℝ => ‖β‖^2 * ρ^2 + ‖β‖^2 * ρ^2 * (1 - ‖β‖^2 * ρ^4) + 4 * C * ρ^2 + 4 * C^2 * ρ^6) (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖β‖^2 * 0^2 + ‖β‖^2 * 0^2 * (1 - ‖β‖^2 * 0^4) + 4 * C * 0^2 + 4 * C^2 * 0^6)) := by
      apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Continuous.tendsto (f := fun ρ : ℝ => ‖β‖^2 * ρ^2 + ‖β‖^2 * ρ^2 * (1 - ‖β‖^2 * ρ^4) + 4 * C * ρ^2 + 4 * C^2 * ρ^6)
      fun_prop
    have hev : ∀ᶠ ρ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ρ ∧ ρ < 1/2 ∧ ‖β‖ * ρ^2 < 1 := by
      have h1 : ∀ᶠ ρ in nhds (0:ℝ), ‖β‖ * ρ^2 < 1 := by
        have : Filter.Tendsto (fun ρ : ℝ => ‖β‖ * ρ^2) (nhds 0) (nhds (‖β‖ * 0^2)) := by
          apply Continuous.tendsto (f := fun ρ : ℝ => ‖β‖ * ρ^2); fun_prop
        exact this.eventually (gt_mem_nhds (by norm_num))
      have h2 : ∀ᶠ ρ in nhds (0:ℝ), ρ < 1/2 := gt_mem_nhds (by norm_num)
      filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds] with ρ a b c
      exact ⟨a, c, b⟩
    have := le_of_tendsto_of_tendsto hl hr (by
      filter_upwards [hev] with ρ hρ
      exact main R hR hR1 ρ hρ.1 hρ.2.1 hρ.2.2)
    simpa using this
  have hfin : ‖β‖^2 * 1^2 - ((1:ℝ)^2)⁻¹ ≤ 0 := by
    have hl : Filter.Tendsto (fun R : ℝ => ‖β‖^2 * R^2 - (R^2)⁻¹) (nhdsWithin 1 (Set.Iio 1)) (nhds (‖β‖^2 * 1^2 - ((1:ℝ)^2)⁻¹)) := by
      apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Filter.Tendsto.sub
      · exact (Continuous.tendsto (f := fun R : ℝ => ‖β‖^2 * R^2) (by fun_prop) 1)
      · exact (Continuous.tendsto (f := fun R : ℝ => R^2) (by fun_prop) 1).inv₀ (by norm_num)
    apply le_of_tendsto hl
    have h2 : ∀ᶠ R in nhds (1:ℝ), 1/2 < R := lt_mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, h2.filter_mono nhdsWithin_le_nhds] with R a b
    exact step R b a
  have : ‖β‖^2 ≤ 1 := by simpa using hfin
  nlinarith [norm_nonneg β]

lemma bieberbach (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hi : Set.InjOn g (Metric.ball 0 1))
    (h0 : g 0 = 0) (hne : deriv g 0 ≠ 0) : ‖deriv (deriv g) 0‖ ≤ 4 * ‖deriv g 0‖ := by
  have hb0 : Metric.ball (0:ℂ) 1 ∈ nhds 0 := Metric.ball_mem_nhds _ one_pos
  have h0b : (0:ℂ) ∈ Metric.ball (0:ℂ) 1 := by simp
  let k := dslope g 0
  have hk : DifferentiableOn ℂ k (Metric.ball 0 1) := (Complex.differentiableOn_dslope hb0).mpr hg
  have hk0 : k 0 = deriv g 0 := dslope_same g 0
  have hgk : ∀ z, g z = z * k z := by
    intro z
    have h1 : (z - 0) • k z = g z - g 0 := sub_smul_dslope g 0 z
    rw [h0] at h1; simpa using h1.symm
  have hkne : ∀ z ∈ Metric.ball (0:ℂ) 1, k z ≠ 0 := by
    intro z hz h
    by_cases hz0 : z = 0
    · rw [hz0, hk0] at h; exact hne h
    · have : g z = g 0 := by rw [hgk, h, h0]; simp
      exact hz0 (hi hz h0b this)
  have hkd : ∀ z ∈ Metric.ball (0:ℂ) 1, HasDerivAt k (deriv k z) z := fun z hz =>
    (hk.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  -- second derivative
  have hg2 : deriv (deriv g) 0 = 2 * deriv k 0 := by
    have h1 : deriv g =ᶠ[nhds 0] fun z => k z + z * deriv k z := by
      filter_upwards [hb0] with z hz
      have h2 : g = fun z => z * k z := funext hgk
      have h3 : HasDerivAt (fun z => z * k z) (1 * k z + z * deriv k z) z := (hasDerivAt_id z).mul (hkd z hz)
      rw [h2, h3.deriv]; ring
    rw [h1.deriv_eq]
    have hk' : HasDerivAt (deriv k) (deriv (deriv k) 0) 0 :=
      ((hk.deriv Metric.isOpen_ball).differentiableAt hb0).hasDerivAt
    have h4 : HasDerivAt (fun z => k z + z * deriv k z) (deriv k 0 + (1 * deriv k 0 + 0 * deriv (deriv k) 0)) 0 :=
      (hkd 0 h0b).add ((hasDerivAt_id (0:ℂ)).mul hk')
    rw [h4.deriv]; ring
  obtain ⟨l, hl⟩ : Complex.IsExactOn (fun z => deriv k z / k z) (Metric.ball 0 1) :=
    ((hk.deriv Metric.isOpen_ball).div hk hkne).isExactOn_ball
  let s : ℂ → ℂ := fun z => Complex.exp (-(l z - l 0)/2)
  have hsd : ∀ z ∈ Metric.ball (0:ℂ) 1, HasDerivAt s (s z * (-(deriv k z / k z)/2)) z := by
    intro z hz
    exact ((((hl z hz).sub_const (l 0)).neg).div_const 2).cexp
  have hs0 : s 0 = 1 := by simp [s]
  have hsk : ∀ z ∈ Metric.ball (0:ℂ) 1, s z^2 * k z = deriv g 0 := by
    intro z hz
    have hdd : ∀ z ∈ Metric.ball (0:ℂ) 1, HasDerivAt (fun z => s z^2 * k z) 0 z := by
      intro z hz
      have h1 := ((hsd z hz).pow 2).mul (hkd z hz)
      refine h1.congr_deriv ?_
      have := hkne z hz
      simp; field_simp; ring
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) 1).isPreconnected
      (fun z hz => (hdd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hdd z hz).deriv) hz h0b
    rw [this, hs0, hk0]; ring
  have hsne : ∀ z, s z ≠ 0 := fun z => Complex.exp_ne_zero _
  have hsq : ∀ z : ℂ, ‖z‖ < 1 → z^2 ∈ Metric.ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by norm_num)
  have hA := bieb_area s (fun z hz => (hsd z hz).differentiableAt.differentiableWithinAt) hs0 (by
    intro z w hz hw hz1 hw1 h
    have e1 := hsk _ (hsq z hz1)
    have e2 := hsk _ (hsq w hw1)
    have h2 : g (z^2) = g (w^2) := by
      rw [hgk, hgk]
      have h3 : s (z^2) * w = s (w^2) * z := by rwa [div_eq_div_iff hz hw] at h
      have h4 : (s (z^2))^2 * w^2 = (s (w^2))^2 * z^2 := by rw [← mul_pow, h3, mul_pow]
      have h5 : (s (z^2))^2 * w^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (hsne _)) (pow_ne_zero _ hw)
      apply mul_left_cancel₀ h5
      calc (s (z^2))^2 * w^2 * (z^2 * k (z^2)) = w^2 * z^2 * ((s (z^2))^2 * k (z^2)) := by ring
        _ = w^2 * z^2 * ((s (w^2))^2 * k (w^2)) := by rw [e1, e2]
        _ = (s (w^2))^2 * z^2 * (w^2 * k (w^2)) := by ring
        _ = _ := by rw [h4]
    have h6 := hi (hsq z hz1) (hsq w hw1) h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h6 with h7 | h7
    · exact h7
    · exfalso
      rw [h6, h7, div_neg, neg_eq_iff_add_eq_zero, ← two_mul] at h
      exact (mul_ne_zero two_ne_zero (div_ne_zero (hsne _) hw)) h)
  rw [(hsd 0 h0b).deriv, hs0, hk0, one_mul, norm_div, norm_neg, norm_div] at hA
  rw [hg2, norm_mul]
  have hp : 0 < ‖deriv g 0‖ := norm_pos_iff.mpr hne
  simp only [Complex.norm_ofNat] at hA ⊢
  rw [div_div, div_le_one (by positivity)] at hA
  linarith

lemma preschwarz_ne (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hi : Set.InjOn f (Metric.ball 0 1))
    (z : ℂ) (hz : ‖z‖ < 1) (hne : deriv f z ≠ 0) :
    (1 - ‖z‖^2) * ‖deriv (deriv f) z‖ ≤ 6 * ‖deriv f z‖ := by
  set c := (starRingEnd ℂ) z with hc
  have hcn : ‖c‖ = ‖z‖ := Complex.norm_conj z
  have hzc : z * c = ((‖z‖^2 : ℝ) : ℂ) := by rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb0 : Metric.ball (0:ℂ) 1 ∈ nhds 0 := Metric.ball_mem_nhds _ one_pos
  have h0b : (0:ℂ) ∈ Metric.ball (0:ℂ) 1 := by simp
  have hden : ∀ w ∈ Metric.ball (0:ℂ) 1, 1 + c * w ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have : ‖c * w‖ = 1 := by
      have : c * w = -1 := by linear_combination h
      rw [this]; simp
    rw [norm_mul, hcn] at this
    nlinarith [norm_nonneg z, norm_nonneg w]
  set q : ℝ := 1 - ‖z‖^2 with hq
  have hq0 : 0 < q := by nlinarith [norm_nonneg z]
  let φ : ℂ → ℂ := fun w => (z + w)/(1 + c * w)
  have hφmem : ∀ w ∈ Metric.ball (0:ℂ) 1, φ w ∈ Metric.ball (0:ℂ) 1 := by
    intro w hw
    have hd := hden w hw
    rw [mem_ball_zero_iff] at hw ⊢
    simp only [φ]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hd)]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_add, Complex.normSq_mul]
    have e : (1 * (starRingEnd ℂ) (c * w)).re = (z * (starRingEnd ℂ) w).re := by
      rw [hc]; simp
    rw [e]
    have e2 : Complex.normSq c = ‖z‖^2 := by rw [Complex.normSq_eq_norm_sq, hcn]
    rw [e2, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, map_one]
    have : 0 < (1 - ‖z‖^2) * (1 - ‖w‖^2) := by
      apply mul_pos hq0; nlinarith [norm_nonneg w]
    nlinarith
  have hφd : ∀ w ∈ Metric.ball (0:ℂ) 1, HasDerivAt φ ((q:ℂ)/(1 + c*w)^2) w := by
    intro w hw
    have hd := hden w hw
    have h1 : HasDerivAt φ ((1 * (1 + c*w) - (z + w) * (c * 1))/(1+c*w)^2) w :=
      ((hasDerivAt_id w).const_add z).div (((hasDerivAt_id w).const_mul c).const_add 1) hd
    refine h1.congr_deriv ?_
    congr 1
    have : (q:ℂ) = 1 - z * c := by rw [hzc, hq]; push_cast; ring
    rw [this]; ring
  have hφi : Set.InjOn φ (Metric.ball 0 1) := by
    intro w hw u hu h
    simp only [φ] at h
    rw [div_eq_div_iff (hden w hw) (hden u hu)] at h
    have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    have : (q:ℂ) = 1 - z * c := by rw [hzc, hq]; push_cast; ring
    apply mul_left_cancel₀ hqc
    rw [this]; linear_combination h
  have hφ0 : φ 0 = z := by simp [φ]
  let g : ℂ → ℂ := fun w => f (φ w) - f z
  have hfd : ∀ w ∈ Metric.ball (0:ℂ) 1, HasDerivAt f (deriv f w) w := fun w hw =>
    (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have hgd : ∀ w ∈ Metric.ball (0:ℂ) 1, HasDerivAt g (deriv f (φ w) * ((q:ℂ)/(1 + c*w)^2)) w := by
    intro w hw
    exact ((hfd _ (hφmem w hw)).comp w (hφd w hw)).sub_const _
  have hg1 : deriv g 0 = deriv f z * q := by
    rw [(hgd 0 h0b).deriv, hφ0]; simp
  have hg2 : deriv (deriv g) 0 = deriv (deriv f) z * q^2 - 2 * c * q * deriv f z := by
    have h1 : deriv g =ᶠ[nhds 0] fun w => deriv f (φ w) * ((q:ℂ)/(1 + c*w)^2) := by
      filter_upwards [hb0] with w hw
      exact (hgd w hw).deriv
    rw [h1.deriv_eq]
    have hzb : φ 0 ∈ Metric.ball (0:ℂ) 1 := hφmem 0 h0b
    have h2 : HasDerivAt (deriv f) (deriv (deriv f) (φ 0)) (φ 0) :=
      ((hf.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hzb)).hasDerivAt
    have h3 := h2.comp 0 (hφd 0 h0b)
    have h4 : HasDerivAt (fun w : ℂ => (q:ℂ)/(1 + c*w)^2) (-(2*c*q)) 0 := by
      have h5 := (hasDerivAt_const (0:ℂ) (q:ℂ)).div ((((hasDerivAt_id (0:ℂ)).const_mul c).const_add 1).pow 2) (by simp)
      refine h5.congr_deriv ?_
      simp; ring
    have h6 := h3.mul h4
    have h7 : deriv (fun w => deriv f (φ w) * ((q:ℂ)/(1 + c*w)^2)) 0 = _ := h6.deriv
    rw [h7]
    simp only [Function.comp, hφ0]
    simp; ring
  have hB := bieberbach g (fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw u hu h => hφi hw hu (hi (hφmem w hw) (hφmem u hu) (by simpa [g] using h)))
    (by simp [g, hφ0]) (by rw [hg1]; exact mul_ne_zero hne (by exact_mod_cast hq0.ne'))
  rw [hg1, hg2] at hB
  have h8 : ‖deriv (deriv f) z * q^2‖ ≤ ‖deriv (deriv f) z * q^2 - 2 * c * q * deriv f z‖ + ‖2 * c * q * deriv f z‖ := by
    have := norm_add_le (deriv (deriv f) z * q^2 - 2 * c * q * deriv f z) (2 * c * q * deriv f z)
    simpa using this
  have hqn : ‖(q:ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
  simp only [norm_mul, norm_pow, hqn, hcn, Complex.norm_ofNat] at h8 hB
  have h9 : 2 * ‖z‖ * q * ‖deriv f z‖ ≤ 2 * q * ‖deriv f z‖ := by
    have : 0 ≤ q * ‖deriv f z‖ := by positivity
    nlinarith
  have h10 : q * (q * ‖deriv (deriv f) z‖) ≤ q * (6 * ‖deriv f z‖) := by nlinarith
  exact le_of_mul_le_mul_left h10 hq0

lemma preschwarz (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hi : Set.InjOn f (Metric.ball 0 1))
    (z : ℂ) (hz : ‖z‖ < 1) :
    (1 - ‖z‖^2) * ‖deriv (deriv f) z‖ ≤ 6 * ‖deriv f z‖ := by
  have hzb : z ∈ Metric.ball (0:ℂ) 1 := by simpa using hz
  have hd1 := hf.deriv Metric.isOpen_ball
  have hd2 := hd1.deriv Metric.isOpen_ball
  have han : AnalyticAt ℂ (deriv f) z := hd1.analyticAt (Metric.isOpen_ball.mem_nhds hzb)
  have hmem := Metric.isOpen_ball.mem_nhds hzb
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · have h1 : deriv (deriv f) z = 0 := by
      have : deriv f =ᶠ[nhds z] fun _ => 0 := h
      rw [this.deriv_eq]; simp
    rw [h1]; simp
  · have hc1 : ContinuousAt (deriv f) z := (hd1.differentiableAt hmem).continuousAt
    have hc2 : ContinuousAt (deriv (deriv f)) z := (hd2.differentiableAt hmem).continuousAt
    have hl : Filter.Tendsto (fun z => (1 - ‖z‖^2) * ‖deriv (deriv f) z‖) (nhdsWithin z {z}ᶜ) (nhds ((1 - ‖z‖^2) * ‖deriv (deriv f) z‖)) := by
      apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
      exact ContinuousAt.tendsto (ContinuousAt.mul (by fun_prop) hc2.norm)
    have hr : Filter.Tendsto (fun z => 6 * ‖deriv f z‖) (nhdsWithin z {z}ᶜ) (nhds (6 * ‖deriv f z‖)) := by
      apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
      exact ContinuousAt.tendsto (ContinuousAt.mul continuousAt_const hc1.norm)
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [h, nhdsWithin_le_nhds hmem] with w hw hwb
    exact preschwarz_ne f hf hi w (by simpa using hwb) hw

lemma ioc_range (g : ℕ → ℝ) (N : ℕ) : ∑ n ∈ Finset.Ioc 0 N, g n = ∑ m ∈ Finset.range N, g (m+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma series_norm (c : ℕ → ℂ) (g : ℂ → ℂ) (h : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => c n * z^n) (g z))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : Summable (fun n => ‖c n‖ * r^n) := by
  have h1 := (h (r:ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr]; exact hr1)).summable.norm
  refine h1.congr (fun n => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]

lemma series_deriv (c : ℕ → ℂ) (g : ℂ → ℂ) (h : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => c n * z^n) (g z))
    (z : ℂ) (hz : ‖z‖ < 1) : DifferentiableAt ℂ g z ∧ HasSum (fun n : ℕ => (((n+1:ℕ):ℂ) * c (n+1)) * z^n) (deriv g z) := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr : 0 ≤ r := (norm_nonneg z).trans hzr.le
  have hs := series_norm c g h r hr hr1
  have hzm : z ∈ Metric.ball (0:ℂ) r := by simpa using hzr
  have hd : ∀ i : ℕ, DifferentiableOn ℂ (fun z => c i * z^i) (Metric.ball (0:ℂ) r) := fun i => by fun_prop
  have hb : ∀ (i : ℕ), ∀ w ∈ Metric.ball (0:ℂ) r, ‖c i * w^i‖ ≤ ‖c i‖ * r^i := by
    intro i w hw
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_pow]; gcongr
  have he : g =ᶠ[nhds z] fun w => ∑' i, c i * w^i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzm] with w hw
    rw [mem_ball_zero_iff] at hw
    exact (h w (hw.trans hr1)).tsum_eq.symm
  constructor
  · have h1 := Complex.differentiableOn_tsum_of_summable_norm hs hd Metric.isOpen_ball hb
    exact (h1.differentiableAt (Metric.isOpen_ball.mem_nhds hzm)).congr_of_eventuallyEq he
  · have h1 := Complex.hasSum_deriv_of_summable_norm hs hd Metric.isOpen_ball hb hzm
    rw [← he.deriv_eq] at h1
    have h2 := (hasSum_nat_add_iff' 1).mpr h1
    simp only [Finset.range_one, Finset.sum_singleton] at h2
    have h3 : deriv (fun z : ℂ => c 0 * z^0) z = 0 := by simp
    rw [h3, sub_zero] at h2
    refine h2.congr_fun ?_
    intro n
    have h4 : HasDerivAt (fun z : ℂ => c (n+1) * z^(n+1)) (c (n+1) * (((n+1:ℕ):ℂ) * z^n)) z := by
      have := (hasDerivAt_pow (n+1) z).const_mul (c (n+1))
      simpa using this
    rw [h4.deriv]; ring

lemma doubling_app (f : ℂ → ℂ) (a : ℕ → ℂ)
    (ha : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => a n * z ^ n) (f z))
    (hi : Set.InjOn f (Metric.ball 0 1)) (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (2*N), ‖((m+1:ℕ):ℂ) * a (m+1)‖^2 ≤ 64828 * ∑ m ∈ Finset.range N, ‖((m+1:ℕ):ℂ) * a (m+1)‖^2 := by
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz =>
    (series_deriv a f ha z (by simpa using hz)).1.differentiableWithinAt
  have h1 : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => (((n+1:ℕ):ℂ) * a (n+1)) * z^n) (deriv f z) := fun z hz => (series_deriv a f ha z hz).2
  set b : ℕ → ℂ := fun n => ((n+1:ℕ):ℂ) * a (n+1) with hbdef
  have h2 : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => ((n:ℂ) * b n) * z^n) (z * deriv (deriv f) z) := by
    intro z hz
    have h3 := (series_deriv b (deriv f) h1 z hz).2.mul_left z
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine h3.congr_fun ?_
    intro n; ring
  have hd1 := hf.deriv Metric.isOpen_ball
  have hd2 := hd1.deriv Metric.isOpen_ball
  apply doubling b _ N hN
  intro r hr hr1
  have p1 := parseval b r hr (series_norm b _ h1 r hr hr1)
  have p2 := parseval (fun n => (n:ℂ) * b n) r hr (series_norm _ _ h2 r hr hr1)
  have hsph : Metric.sphere (0:ℂ) |r| ⊆ Metric.ball 0 1 := by
    intro z hz
    rw [abs_of_nonneg hr] at hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff, hz]; exact hr1
  have e1 : Real.circleAverage (fun z => ‖∑' n, b n * z^n‖^2) 0 r = Real.circleAverage (fun z => ‖deriv f z‖^2) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have := hsph hz
    rw [mem_ball_zero_iff] at this
    show ‖∑' n, b n * z^n‖^2 = _
    rw [(h1 z this).tsum_eq]
  have e2 : Real.circleAverage (fun z => ‖∑' n : ℕ, ((n:ℂ) * b n) * z^n‖^2) 0 r = Real.circleAverage (fun z => ‖z * deriv (deriv f) z‖^2) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have := hsph hz
    rw [mem_ball_zero_iff] at this
    show ‖∑' n : ℕ, ((n:ℂ) * b n) * z^n‖^2 = _
    rw [(h2 z this).tsum_eq]
  rw [e1] at p1
  rw [e2] at p2
  have p2' : HasSum (fun m : ℕ => (m:ℝ)^2 * ‖b m‖^2 * r^(2*m)) (Real.circleAverage (fun z => ‖z * deriv (deriv f) z‖^2) 0 r) := by
    refine p2.congr_fun ?_
    intro m
    rw [norm_mul (m:ℂ) (b m), Complex.norm_natCast]; ring
  refine ⟨p1.summable, p2'.summable, ?_⟩
  rw [p1.tsum_eq, p2'.tsum_eq]
  have c1 : ContinuousOn (fun z => ‖deriv f z‖^2) (Metric.sphere (0:ℂ) |r|) := ((hd1.continuousOn.mono hsph).norm).pow 2
  have c2 : ContinuousOn (fun z => ‖z * deriv (deriv f) z‖^2) (Metric.sphere (0:ℂ) |r|) := ((continuousOn_id.mul (hd2.continuousOn.mono hsph)).norm).pow 2
  have k1 : Real.circleAverage (fun z => (1-r^2)^2 * ‖z * deriv (deriv f) z‖^2) 0 r = (1-r^2)^2 * Real.circleAverage (fun z => ‖z * deriv (deriv f) z‖^2) 0 r :=
    Real.circleAverage_fun_smul (a := (1-r^2)^2) (f := fun z : ℂ => ‖z * deriv (deriv f) z‖^2)
  have k2 : Real.circleAverage (fun z => (36*r^2) * ‖deriv f z‖^2) 0 r = (36*r^2) * Real.circleAverage (fun z => ‖deriv f z‖^2) 0 r :=
    Real.circleAverage_fun_smul (a := 36*r^2) (f := fun z : ℂ => ‖deriv f z‖^2)
  rw [← k1, ← k2]
  apply Real.circleAverage_mono (continuousOn_const.mul c2).circleIntegrable' (continuousOn_const.mul c1).circleIntegrable'
  intro z hz
  have hzb := hsph hz
  rw [mem_ball_zero_iff] at hzb
  have hzr : ‖z‖ = r := by rw [abs_of_nonneg hr] at hz; simpa using hz
  have hp := preschwarz f hf hi z hzb
  rw [hzr] at hp
  show (1-r^2)^2 * ‖z * deriv (deriv f) z‖^2 ≤ (36*r^2) * ‖deriv f z‖^2
  rw [norm_mul, hzr]
  have h5 : 0 ≤ (1 - r^2) * ‖deriv (deriv f) z‖ := mul_nonneg (by nlinarith) (norm_nonneg _)
  have h6 := pow_le_pow_left₀ h5 hp 2
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg r)
  linarith

lemma area_fin (f : ℂ → ℂ) (a : ℕ → ℂ)
    (ha : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => a n * z ^ n) (f z))
    (hi : Set.InjOn f (Metric.ball 0 1)) (M : ℝ) (hM : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ M) :
    Summable (fun n : ℕ => (n:ℝ) * ‖a n‖^2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz =>
    (series_deriv a f ha z (by simpa using hz)).1.differentiableWithinAt
  have h1 : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => (((n+1:ℕ):ℂ) * a (n+1)) * z^n) (deriv f z) := fun z hz => (series_deriv a f ha z hz).2
  set b : ℕ → ℂ := fun n => ((n+1:ℕ):ℂ) * a (n+1) with hbdef
  have hd1 := hf.deriv Metric.isOpen_ball
  have main : ∀ N : ℕ, ∀ R : ℝ, 0 < R → R < 1 → ∑ m ∈ Finset.range N, ‖b m‖^2 * (R^(2*m+2) / (m+1)) ≤ M^2 := by
    intro N R hR hR1
    let A : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R}
    have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hAb : A ⊆ Metric.ball 0 1 := fun z hz => by rw [mem_ball_zero_iff]; exact hz.2.trans hR1
    have harea := area_le f A (Metric.closedBall 0 M) hAo (hf.mono hAb) (hi.mono hAb)
      (fun z hz => by rw [mem_closedBall_zero_iff]; exact hM z (hz.2.trans hR1))
    have hlow := polar_lb (fun z => ‖deriv f z‖^2) ((measurable_deriv f).norm.pow_const 2) (fun z => by positivity)
      (fun r => ∑ m ∈ Finset.range N, ‖b m‖^2 * r^(2*m)) 0 R le_rfl hR
      (by
        intro r hr
        have hc1 : Continuous (fun θ : ℝ => deriv f (circleMap 0 r θ)) := by
          apply hd1.continuousOn.comp_continuous (continuous_circleMap 0 r)
          intro θ; rw [mem_ball_zero_iff]; simp only [norm_circleMap_zero]; rw [abs_of_pos hr.1]; exact hr.2.trans hR1
        exact hc1.norm.pow 2)
      (fun r hr => by have := hr.1
                      positivity)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by
        intro r hr
        have p1 := parseval b r hr.1.le (series_norm b _ h1 r hr.1.le (hr.2.trans hR1))
        refine (sum_le_hasSum (Finset.range N) (fun m _ => by have := hr.1
                                                              positivity) p1).trans (le_of_eq ?_)
        apply Real.circleAverage_congr_sphere
        intro z hz
        rw [abs_of_pos hr.1, mem_sphere_zero_iff_norm] at hz
        show ‖∑' n, b n * z^n‖^2 = _
        rw [(h1 z (by rw [hz]; exact hr.2.trans hR1)).tsum_eq])
    have hint : ∫ r in (0:ℝ)..R, r * ∑ m ∈ Finset.range N, ‖b m‖^2 * r^(2*m) = ∑ m ∈ Finset.range N, ‖b m‖^2 * (R^(2*m+2) / (2*m+2)) := by
      have : ∀ r : ℝ, r * ∑ m ∈ Finset.range N, ‖b m‖^2 * r^(2*m) = ∑ m ∈ Finset.range N, ‖b m‖^2 * r^(2*m+1) := by
        intro r; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      simp_rw [this]
      rw [intervalIntegral.integral_finset_sum (fun m _ => by apply Continuous.intervalIntegrable; fun_prop)]
      apply Finset.sum_congr rfl
      intro m _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      congr 1
      push_cast
      simp
      ring_nf
    have hall := hlow.trans harea
    have hpi : ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hint, Complex.volume_closedBall, ← ENNReal.ofReal_pow hM0, hpi, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hall
    have hpp := Real.pi_pos
    have e : ∑ m ∈ Finset.range N, ‖b m‖^2 * (R^(2*m+2) / (m+1)) = 2 * ∑ m ∈ Finset.range N, ‖b m‖^2 * (R^(2*m+2) / (2*m+2)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      have : (m:ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [e]
    apply le_of_mul_le_mul_left _ hpp
    linarith
  have fin : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖b m‖^2 * ((1:ℝ)^(2*m+2) / (m+1)) ≤ M^2 := by
    intro N
    have hl : Filter.Tendsto (fun R : ℝ => ∑ m ∈ Finset.range N, ‖b m‖^2 * (R^(2*m+2) / (m+1))) (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ m ∈ Finset.range N, ‖b m‖^2 * ((1:ℝ)^(2*m+2) / (m+1)))) := by
      apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
      exact Continuous.tendsto (f := fun R : ℝ => ∑ m ∈ Finset.range N, ‖b m‖^2 * (R^(2*m+2) / (m+1))) (by fun_prop) 1
    apply le_of_tendsto hl
    have h2 : ∀ᶠ R in nhds (1:ℝ), 0 < R := lt_mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with R p q
    exact main N R q p
  rw [← summable_nat_add_iff 1]
  apply summable_of_sum_range_le (c := M^2) (fun n => by positivity)
  intro N
  refine le_trans (le_of_eq ?_) (fin N)
  apply Finset.sum_congr rfl
  intro m _
  simp only [hbdef]
  rw [norm_mul, Complex.norm_natCast]
  push_cast
  have : (m:ℝ) + 1 ≠ 0 := by positivity
  field_simp
  simp

def EE : Set ℕ := {n | n = 1 ∨ ∃ k t : ℕ, 2 ≤ k ∧ n = 2^(k^2) + 1 + k*t ∧ k*t < 2^(k^2)}

lemma EE_shell (j : ℕ) (h : (shell EE j).Nonempty) : ∃ k, j = k^2 := by
  classical
  obtain ⟨n, hn⟩ := h
  unfold shell at hn
  obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
  rw [Finset.mem_Ioc] at hn1
  rcases hn2 with h1 | ⟨k, t, hk, h1, h2⟩
  · have := Nat.one_le_two_pow (n := j); omega
  · refine ⟨k, ?_⟩
    have h3 : 2^j < 2^(k^2+1) := by rw [pow_succ]; omega
    have h4 : 2^(k^2) < 2^(j+1) := by omega
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    have h6 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h4
    omega

lemma EE_occ (J : ℕ) : occupiedCount EE J ≤ Nat.sqrt J + 1 := by
  classical
  unfold occupiedCount
  calc _ ≤ ((Finset.range (Nat.sqrt J + 1)).image (fun k => k^2)).card := by
        apply Finset.card_le_card
        intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
        obtain ⟨k, hk⟩ := EE_shell j h2
        rw [Finset.mem_image]
        refine ⟨k, ?_, hk.symm⟩
        rw [Finset.mem_range] at h1 ⊢
        have : k ≤ Nat.sqrt J := by rw [Nat.le_sqrt']; omega
        omega
    _ ≤ _ := Finset.card_image_le.trans (by simp)

lemma EE_density : upperShellDensity EE = 0 := by
  unfold upperShellDensity
  apply Filter.Tendsto.limsup_eq
  have h1 : Filter.Tendsto (fun j : ℕ => 2 * (√((j:ℝ)+1))⁻¹) Filter.atTop (nhds (2 * 0)) := by
    apply Filter.Tendsto.const_mul
    apply Filter.Tendsto.inv_tendsto_atTop
    apply Real.tendsto_sqrt_atTop.comp
    exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [mul_zero] at h1
  refine squeeze_zero (fun j => by positivity) (fun j => ?_) h1
  have h2 : (occupiedCount EE (j+1) : ℝ) ≤ 2 * √((j:ℝ)+1) := by
    have h3 : (occupiedCount EE (j+1) : ℝ) ≤ (Nat.sqrt (j+1) : ℝ) + 1 := by exact_mod_cast EE_occ (j+1)
    have h4 : (Nat.sqrt (j+1) : ℝ) ≤ √((j:ℝ)+1) := by
      have := Real.nat_sqrt_le_real_sqrt (a := j+1)
      push_cast at this; exact this
    have h5 : 1 ≤ √((j:ℝ)+1) := by rw [Real.one_le_sqrt]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    linarith
  have h6 : 0 < √((j:ℝ)+1) := by positivity
  have h7 : √((j:ℝ)+1) * √((j:ℝ)+1) = (j:ℝ)+1 := Real.mul_self_sqrt (by positivity)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 2 * √((j:ℝ)+1) := h2
    _ = 2 * (√((j:ℝ)+1))⁻¹ * (√((j:ℝ)+1) * √((j:ℝ)+1)) := by field_simp
    _ = _ := by rw [h7]

lemma EE_mass (k : ℕ) (hk : 2 ≤ k) : 1/(2*(k:ℝ)) ≤ shellMass EE (k^2) := by
  classical
  set N := 2^(k^2) with hN
  have hN0 : 0 < N := by positivity
  have hsub : (Finset.range ((N-1)/k+1)).image (fun t => N + 1 + k*t) ⊆ shell EE (k^2) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range] at ht
    have h1 : k * t ≤ N - 1 := (Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp ht)).trans (Nat.mul_div_le _ _)
    unfold shell
    apply Finset.mem_filter.mpr
    constructor
    · rw [Finset.mem_Ioc, pow_succ 2 (k^2), ← hN]; omega
    · exact Or.inr ⟨k, t, hk, rfl, by omega⟩
  unfold shellMass
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity))
  rw [Finset.sum_image (by
    intro x _ y _ h
    have h' : N + 1 + k*x = N + 1 + k*y := h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by omega))]
  have h2 : ∀ t ∈ Finset.range ((N-1)/k+1), (1:ℝ)/(2*N) ≤ ((N+1+k*t : ℕ):ℝ)⁻¹ := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h1 : k * t ≤ N - 1 := (Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp ht)).trans (Nat.mul_div_le _ _)
    rw [one_div]
    apply inv_anti₀ (by positivity)
    have : N + 1 + k*t ≤ 2*N := by omega
    exact_mod_cast this
  refine le_trans ?_ (Finset.sum_le_sum h2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : N ≤ k * ((N-1)/k+1) := by
    have := Nat.lt_mul_div_succ (N-1) (by omega : 0 < k)
    omega
  have h4 : (N:ℝ) ≤ k * (((N-1)/k+1 : ℕ):ℝ) := by exact_mod_cast h3
  have hk0 : (0:ℝ) < k := by positivity
  have hN0' : (0:ℝ) < N := by exact_mod_cast hN0
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma EE_div : DivergentReciprocals EE := by
  intro hs
  have h1 : Summable (Set.indicator EE (fun n : ℕ => (n:ℝ)⁻¹)) := summable_subtype_iff_indicator.mp hs
  have h2 := blocks_summable _ (fun n => Set.indicator_nonneg (fun n _ => by positivity) n) h1
  simp_rw [← shellMass_eq] at h2
  have hinj : Function.Injective (fun k : ℕ => (k+2)^2) := by
    intro x y h
    have : x + 2 = y + 2 := Nat.pow_left_injective (n := 2) (by norm_num) h
    omega
  have h3 := h2.comp_injective hinj
  have h4 : Summable (fun k : ℕ => 1/(2*((k+2:ℕ):ℝ))) :=
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => EE_mass (k+2) (by omega)) h3
  have h5 : Summable (fun k : ℕ => 1/((k+2:ℕ):ℝ)) := by
    refine (h4.mul_left 2).congr (fun k => ?_)
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)) 2).mp h5)

lemma EE_gaps : GapsTendToInfinity EE := by
  intro B
  refine ⟨2^((B+2)^2+1)+1, ?_⟩
  intro m hm n hn hBm hmn
  have hp := Nat.one_le_two_pow (n := (B+2)^2+1)
  rcases hm with h1 | ⟨k, t, hk, h1, h2⟩
  · omega
  rcases hn with h3 | ⟨l, u, hl, h3, h4⟩
  · omega
  have h5 : 2^((B+2)^2+1) < 2^(k^2+1) := by rw [pow_succ 2 (k^2)]; omega
  have h6 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h5
  have h7 : B + 2 < k := lt_of_pow_lt_pow_left₀ 2 (by omega) (by omega)
  rcases lt_trichotomy k l with h | h | h
  · have h8 : k^2 + 2 ≤ l^2 := by nlinarith
    have h9 : 2^(k^2+2) ≤ 2^(l^2) := Nat.pow_le_pow_right (by norm_num) h8
    rw [pow_add] at h9
    have h10 : k^2 < 2^(k^2) := Nat.lt_two_pow_self
    have h11 : k ≤ k^2 := by nlinarith
    omega
  · subst h
    have h8 : k * t < k * u := by omega
    have h9 : t < u := Nat.lt_of_mul_lt_mul_left h8
    have h10 : k * (t+1) ≤ k * u := Nat.mul_le_mul_left k h9
    rw [mul_add] at h10
    omega
  · have h8 : l^2 + 1 ≤ k^2 := by nlinarith
    have h9 : 2^(l^2+1) ≤ 2^(k^2) := Nat.pow_le_pow_right (by norm_num) h8
    rw [pow_succ] at h9
    omega

lemma EE_all : ∃ E : Set ℕ, 0 ∉ E ∧ 1 ∈ E ∧ E.Infinite ∧ DivergentReciprocals E ∧
      GapsTendToInfinity E ∧ upperShellDensity E = 0 := by
  refine ⟨EE, ?_, Or.inl rfl, ?_, EE_div, EE_gaps, EE_density⟩
  · rintro (h | ⟨k, t, _, h, _⟩) <;> omega
  · intro hfin
    haveI := hfin.to_subtype
    exact EE_div Summable.of_finite

end Prove2MeErdosHerzogPiranianUnivalentSeries.Proof_exponent_obstruction

open Prove2MeErdosHerzogPiranianUnivalentSeries.Proof_exponent_obstruction

theorem Prove2MeErdosHerzogPiranianUnivalentSeries.exponent_obstruction :
    (∀ (f : ℂ → ℂ) (a : ℕ → ℂ) (E : Set ℕ),
      (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => a n * z ^ n) (f z)) →
      Set.InjOn f {z : ℂ | ‖z‖ < 1} →
      (∃ M : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ M) →
      ¬ Summable (fun n : ℕ => ‖a n‖) →
      0 ∉ E → (∀ n : ℕ, 0 < n → a n ≠ 0 → n ∈ E) →
      DivergentReciprocals E ∧ (1 : ℝ) / 16 < upperShellDensity E ∧
      ¬ Summable (fun j : ℕ => shellMass E j / (2 : ℝ) ^ deficit E (j + 1))) ∧
    ∃ E : Set ℕ, 0 ∉ E ∧ 1 ∈ E ∧ E.Infinite ∧ DivergentReciprocals E ∧
      GapsTendToInfinity E ∧ upperShellDensity E = 0 := by
  refine ⟨?_, EE_all⟩
  intro f a E ha hi hM hns h0 hE
  obtain ⟨M, hM⟩ := hM
  have hball : {z : ℂ | ‖z‖ < 1} = Metric.ball 0 1 := by ext z; simp
  rw [hball] at hi
  have hα : ∀ n, 0 ≤ ‖a n‖ := fun n => norm_nonneg _
  have hE' : ∀ n, 0 < n → ‖a n‖ ≠ 0 → n ∈ E := fun n hn h => hE n hn (norm_ne_zero_iff.mp h)
  have hd : ∀ J, HH (fun n => ‖a n‖) (J+1) ≤ 64828 * HH (fun n => ‖a n‖) J := by
    intro J
    have h := doubling_app f a ha hi (2^J) Nat.one_le_two_pow
    have e : ∀ J, HH (fun n => ‖a n‖) J = ∑ m ∈ Finset.range (2^J), ‖((m+1:ℕ):ℂ) * a (m+1)‖^2 := by
      intro J
      unfold HH
      rw [ioc_range (fun n : ℕ => (n:ℝ)^2 * ‖a n‖^2)]
      apply Finset.sum_congr rfl
      intro m _
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [e, e, pow_succ, mul_comm (2^J) 2]
    exact h
  have hA := area_fin f a ha hi M hM
  have hw := weighted_part (fun n => ‖a n‖) hα E hE' hd hA hns
  exact ⟨div_of_weighted E hw, density_part (fun n => ‖a n‖) hα E hE' hd hns, hw⟩
