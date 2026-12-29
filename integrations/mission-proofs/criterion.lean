-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeCatalystEntropy.Proof_criterion.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeCatalystEntropy

open MeasureTheory

open Prove2MeCatalystEntropy

namespace Prove2MeCatalystEntropy.Proof_criterion

lemma fac_bound (N k j : ℕ) (hN : 1 ≤ N) :
    |((k - j : ℕ) : ℝ) / (N + ((k - j : ℕ) : ℝ)) - (k : ℝ) / (N + k)| ≤ (j : ℝ) / N := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  rcases le_total j k with h | h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : j + l - j = l := by omega
    rw [e]
    push_cast
    have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have : (l:ℝ) / (N + l) - (j + l) / (N + (j + l)) = - (j * N / ((N + l) * (N + (j + l)))) := by
      field_simp
      ring
    rw [this, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hN0]
    have h1 : (N:ℝ) * N ≤ (N + l) * (N + (j + l)) := by
      apply mul_le_mul <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hj]
  · have e : k - j = 0 := by omega
    rw [e]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hkj : (k:ℝ) ≤ j := by exact_mod_cast h
    simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by linarith) hkj hN0 (by linarith)

noncomputable def RR (N k j : ℕ) : ℝ := ∏ i ∈ Finset.range j, ((k - i : ℕ) : ℝ) / (N + ((k - i : ℕ) : ℝ))

lemma RR_mem (N k j : ℕ) (hN : 1 ≤ N) : 0 ≤ RR N k j ∧ RR N k j ≤ 1 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · exact Finset.prod_nonneg fun i _ => by positivity
  · apply Finset.prod_le_one
    · intro i _; positivity
    · intro i _
      rw [div_le_one (by positivity)]
      linarith

lemma RR_bound (N k j : ℕ) (hN : 1 ≤ N) : |RR N k j - ((k : ℝ) / (N + k)) ^ j| ≤ (j:ℝ)^2 / N := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  induction j with
  | zero => simp [RR]
  | succ j ih =>
    have h1 := fac_bound N k j hN
    set f := ((k - j : ℕ) : ℝ) / (N + ((k - j : ℕ) : ℝ)) with hf
    set z := (k : ℝ) / (N + k) with hz
    have hf0 : 0 ≤ f := by positivity
    have hf1 : f ≤ 1 := by rw [hf, div_le_one (by positivity)]; linarith
    have hz0 : 0 ≤ z := by positivity
    have hz1 : z ≤ 1 := by rw [hz, div_le_one (by positivity)]; linarith
    have hzj : z ^ j ≤ 1 := pow_le_one₀ hz0 hz1
    have e : RR N k (j+1) - z^(j+1) = (RR N k j - z^j) * f + z^j * (f - z) := by
      rw [RR, Finset.prod_range_succ, ← RR, ← hf]; ring
    rw [e]
    calc _ ≤ |(RR N k j - z^j) * f| + |z^j * (f - z)| := abs_add_le _ _
      _ = |RR N k j - z^j| * f + z^j * |f - z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hf0, abs_of_nonneg (by positivity : 0 ≤ z^j)]
      _ ≤ (j:ℝ)^2/N * 1 + 1 * (j / N) := by gcongr
      _ ≤ _ := by
        push_cast
        rw [mul_one, one_mul, ← add_div]
        gcongr
        nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

lemma choose_RR (N k j : ℕ) (hN : 1 ≤ N) :
    (if j ≤ k then ((N + (k - j)).choose N : ℝ) else 0) = (N + k).choose N * RR N k j := by
  induction j with
  | zero => simp [RR]
  | succ j ih =>
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [RR, Finset.prod_range_succ, ← RR, ← mul_assoc, ← ih]
    by_cases h : j + 1 ≤ k
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
      have e1 : j + 1 + l - (j+1) = l := by omega
      have e2 : j + 1 + l - j = l + 1 := by omega
      rw [if_pos h, if_pos (by omega), e1, e2]
      have := Nat.choose_mul_succ_eq (N + l) N
      have e3 : N + l + 1 - N = l + 1 := by omega
      rw [e3] at this
      have t : (((N + l).choose N : ℝ)) * (N + l + 1) = ((N + (l + 1)).choose N) * (l + 1) := by
        exact_mod_cast this
      push_cast
      have : (0:ℝ) < N + (l + 1) := by positivity
      rw [mul_div_assoc', eq_div_iff this.ne']
      linarith
    · rw [if_neg h]
      by_cases h2 : j ≤ k
      · have : k - j = 0 := by omega
        rw [this]; simp
      · rw [if_neg h2]; simp

lemma poly_mult (q : ℕ → ℝ) (d : ℕ) (m : ℝ) (hm : 0 < m)
    (hq : ∀ w ∈ Set.Icc (0:ℝ) 1, m ≤ ∑ j ∈ Finset.range d, q j * w ^ j) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ 0 < b 0 ∧ Summable (fun n : ℕ => ((n:ℝ) + 1) * b n) ∧
      ∀ n : ℕ, 0 ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (if ij.1 < d then q ij.1 else 0) * b ij.2 := by
  have ht : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range d,
      |q j| * (((1 + 1 / (N:ℝ)) ^ j - 1) + (j:ℝ)^2 / N)) Filter.atTop (nhds 0) := by
    have h0 : (0:ℝ) = ∑ j ∈ Finset.range d, |q j| * (((1 + 0) ^ j - 1) + 0) := by simp
    rw [h0]
    apply tendsto_finsetSum
    intro j _
    apply Filter.Tendsto.const_mul
    apply Filter.Tendsto.add
    · exact ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow j).sub_const 1
    · exact tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N, hN1, hN⟩ := ((ht.eventually (gt_mem_nhds hm)).and (Filter.eventually_ge_atTop 1)).exists
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set σ : ℝ := 1 + 1 / (N:ℝ) with hσ
  have hσ1 : 1 < σ := by rw [hσ]; have : (0:ℝ) < 1 / N := by positivity
                         linarith
  have hσ0 : 0 < σ := by linarith
  refine ⟨fun k => σ⁻¹ ^ k * ((N + k).choose N : ℝ), fun n => by positivity, by simp, ?_, ?_⟩
  · have hs := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) (N+1) (r := σ⁻¹)
      (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hσ1)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left ((N:ℝ)+1))
    have h1 : (n + 1) * (N + n).choose N ≤ (N + 1) * (n + (N+1)).choose (N+1) := by
      have h2 := Nat.add_one_mul_choose_eq (N + n) N
      have e : n + (N + 1) = N + n + 1 := by ring
      rw [e, mul_comm (N+1), ← h2]
      gcongr
      omega
    have h3 : ((n:ℝ) + 1) * (N + n).choose N ≤ (N + 1) * (n + (N+1)).choose (N+1) := by
      exact_mod_cast h1
    have h4 : 0 ≤ σ⁻¹ ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  · intro k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have e : ∑ j ∈ Finset.range k.succ, (if j < d then q j else 0) * (σ⁻¹ ^ (k - j) * ((N + (k-j)).choose N : ℝ))
        = ∑ j ∈ Finset.range d, q j * (σ⁻¹^k * (N + k).choose N * (σ^j * RR N k j)) := by
      have e1 : ∀ j ∈ Finset.range d, q j * (σ⁻¹^k * (N + k).choose N * (σ^j * RR N k j)) =
          if j ≤ k then q j * (σ⁻¹ ^ (k - j) * ((N + (k-j)).choose N : ℝ)) else 0 := by
        intro j _
        have := choose_RR N k j hN
        have e2 : q j * (σ⁻¹^k * (N + k).choose N * (σ^j * RR N k j)) =
          q j * (σ⁻¹^k * σ^j) * ((N + k).choose N * RR N k j) := by ring
        rw [e2, ← this]
        split_ifs with h
        · have : σ⁻¹^k * σ^j = σ⁻¹^(k-j) := by
            conv_lhs => rw [← Nat.sub_add_cancel h]
            rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow, mul_one]
          rw [this]; ring
        · simp
      rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    refine le_of_le_of_eq ?_ e.symm
    have e3 : ∑ j ∈ Finset.range d, q j * (σ⁻¹^k * (N + k).choose N * (σ^j * RR N k j)) =
       (σ⁻¹^k * (N + k).choose N) * ∑ j ∈ Finset.range d, q j * (σ^j * RR N k j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e3]
    apply mul_nonneg (by positivity)
    have hz : (k:ℝ) / (N + k) ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith
    have h5 := hq _ hz
    have h6 : ∑ j ∈ Finset.range d, q j * ((k:ℝ) / (N + k)) ^ j - ∑ j ∈ Finset.range d, q j * (σ^j * RR N k j)
        ≤ ∑ j ∈ Finset.range d, |q j| * ((σ ^ j - 1) + (j:ℝ)^2 / N) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      gcongr
      have h7 := RR_bound N k j hN
      have h8 := RR_mem N k j hN
      have h9 : 1 ≤ σ ^ j := one_le_pow₀ hσ1.le
      rw [abs_le] at h7 ⊢
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h9) h8.1, mul_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 h8.2)]
    linarith

open PowerSeries in
lemma inv_mult (r : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (hr : ∀ n, 0 ≤ r n) (hr0 : r 0 = 0)
    (hs : Summable (fun n : ℕ => ((n:ℝ) + 1) * r n)) (hlt : ∑' n : ℕ, ((n:ℝ) + 1) * r n < ε) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ 0 < g 0 ∧ Summable (fun n : ℕ => ((n:ℝ) + 1) * g n) ∧
      (PowerSeries.C ε - PowerSeries.mk r) * PowerSeries.mk g = 1 := by
  have hc : constantCoeff (C ε - mk r) ≠ 0 := by
    rw [map_sub, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, hr0]
    simpa using hε.ne'
  set G := (C ε - mk r)⁻¹ with hG
  have hmul : (C ε - mk r) * G = 1 := PowerSeries.mul_inv_cancel _ hc
  set g : ℕ → ℝ := fun n => coeff n G with hg
  have hmk : mk g = G := by ext n; simp [hg]
  have hrec : ∀ n : ℕ, ε * g n = (if n = 0 then 1 else 0) + ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, r ij.1 * g ij.2 := by
    intro n
    have := congrArg (coeff n) hmul
    rw [sub_mul, map_sub, coeff_C_mul, coeff_mul, coeff_one] at this
    simp only [coeff_mk] at this
    simp only [hg]
    linarith
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 : 0 ≤ ε * g n := by
        rw [hrec]
        apply add_nonneg
        · split_ifs <;> norm_num
        · apply Finset.sum_nonneg
          intro ij hij
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          rcases Nat.eq_zero_or_pos ij.1 with h | h
          · rw [h, hr0]; simp
          · exact mul_nonneg (hr _) (ih _ (by omega))
      exact nonneg_of_mul_nonneg_right h1 hε
  refine ⟨g, hg0, ?_, ?_, by rw [hmk, hmul]⟩
  · have := hrec 0
    simp [hr0] at this
    by_contra h
    have h2 : g 0 = 0 := le_antisymm (not_lt.1 h) (hg0 0)
    rw [h2] at this; simp at this
  · set ρ := ∑' n : ℕ, ((n:ℝ) + 1) * r n with hρ
    apply summable_of_sum_range_le (c := 1 / (ε - ρ)) (fun n => mul_nonneg (by positivity) (hg0 n))
    intro K
    rw [le_div_iff₀ (by linarith)]
    set S := ∑ n ∈ Finset.range K, ((n:ℝ) + 1) * g n with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (hg0 n)
    have h1 : ε * S ≤ 1 + ∑ n ∈ Finset.range K, ∑ j ∈ Finset.range (n+1), (((j:ℝ)+1) * r j) * ((((n-j:ℕ):ℝ)+1) * g (n-j)) := by
      have h2 : ∑ n ∈ Finset.range K, (if n = 0 then (1:ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num
      refine le_trans ?_ (add_le_add_left h2 _)
      rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro n _
      have h3 := hrec n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h3
      have : ε * (((n:ℝ)+1) * g n) = ((n:ℝ)+1) * (ε * g n) := by ring
      rw [this, h3, mul_add, Finset.mul_sum]
      apply add_le_add
      · split_ifs with h
        · simp [h]
        · simp
      · apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have e : (n:ℝ) = j + ((n-j:ℕ):ℝ) := by
          rw [← Nat.cast_add]; congr 1; omega
        have h4 : (n:ℝ) + 1 ≤ (j+1) * (((n-j:ℕ):ℝ)+1) := by
          have : (0:ℝ) ≤ j * ((n-j:ℕ):ℝ) := by positivity
          nlinarith
        have h5 : 0 ≤ r j * g (n-j) := mul_nonneg (hr _) (hg0 _)
        calc _ ≤ _ := mul_le_mul_of_nonneg_right h4 h5
          _ = _ := by ring
    rw [Finset.sum_range_diag_flip K (fun j k => (((j:ℝ)+1) * r j) * (((k:ℝ)+1) * g k))] at h1
    have h6 : ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range (K - m), (((m:ℝ)+1) * r m) * (((k:ℝ)+1) * g k) ≤ ρ * S := by
      calc _ ≤ ∑ m ∈ Finset.range K, (((m:ℝ)+1) * r m) * S := by
            apply Finset.sum_le_sum
            intro m _
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hr m))
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro a; simp only [Finset.mem_range]; omega
            · intro i _ _; exact mul_nonneg (by positivity) (hg0 i)
        _ ≤ _ := by
            rw [← Finset.sum_mul]
            apply mul_le_mul_of_nonneg_right _ hS0
            exact hs.sum_le_tsum _ (fun i _ => mul_nonneg (by positivity) (hr i))
    linarith

lemma conv_moment (b g : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (hg : ∀ n, 0 ≤ g n)
    (hbs : Summable (fun n : ℕ => ((n:ℝ) + 1) * b n)) (hgs : Summable (fun n : ℕ => ((n:ℝ) + 1) * g n)) :
    Summable (fun n : ℕ => ((n:ℝ) + 1) * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * g ij.2) := by
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hbs.norm hgs.norm).of_norm
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun ij _ => mul_nonneg (hb _) (hg _))) (fun n => ?_) h
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ij hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  have e : (n:ℝ) = ij.1 + ij.2 := by rw [← Nat.cast_add, hij]
  have h4 : (n:ℝ) + 1 ≤ (ij.1+1) * (ij.2+1) := by
    have : (0:ℝ) ≤ (ij.1:ℝ) * ij.2 := by positivity
    nlinarith
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hb _) (hg _))
    _ = _ := by ring

noncomputable def lseq (b : ℕ → ℝ) (R : ℝ) : ℕ → ℝ
  | n => (((⌊R ^ n * ∑ j : Fin n, lseq b R j.1 * b (n - j.1)⌋₊ : ℝ) + 1) * R⁻¹ ^ n
      - ∑ j : Fin n, lseq b R j.1 * b (n - j.1)) / b 0
decreasing_by all_goals exact j.2

open PowerSeries in
lemma round_mult (u b : ℕ → ℝ) (R : ℝ) (hR : 1 < R) (hb : ∀ n, 0 ≤ b n) (hb0 : 0 < b 0)
    (hbs : Summable (fun n : ℕ => ((n:ℝ) + 1) * b n))
    (hub : ∀ n : ℕ, 0 ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, u ij.1 * b ij.2) :
    ∃ m : ℕ → ℕ, 0 < m 0 ∧ Summable (fun n : ℕ => ((n:ℝ) + 1) * (m n * R⁻¹ ^ n)) ∧
      ∀ n : ℕ, 0 ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, u ij.1 * (m ij.2 * R⁻¹ ^ ij.2) := by
  have hR0 : 0 < R := by linarith
  set l := lseq b R with hl
  set q : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, l j * b (n - j) with hq
  have hlrec : ∀ n, l n = (((⌊R ^ n * q n⌋₊ : ℝ) + 1) * R⁻¹ ^ n - q n) / b 0 := by
    intro n
    rw [hl, lseq, hq]
    simp only [Finset.sum_range]
    rfl
  have hinv : ∀ n : ℕ, R ^ n * R⁻¹ ^ n = 1 := by
    intro n; rw [← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow]
  have hl0 : ∀ n, 0 ≤ l n ∧ l n ≤ R⁻¹ ^ n / b 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hq0 : 0 ≤ q n := Finset.sum_nonneg fun j hj =>
        mul_nonneg (ih j (Finset.mem_range.1 hj)).1 (hb _)
      have hp : 0 < R⁻¹ ^ n := by positivity
      have h1 := Nat.lt_floor_add_one (R ^ n * q n)
      have h2 := Nat.floor_le (by positivity : 0 ≤ R ^ n * q n)
      have e : R ^ n * q n * R⁻¹ ^ n = q n := by
        rw [mul_right_comm, hinv, one_mul]
      have h3 := mul_lt_mul_of_pos_right h1 hp
      have h4 := mul_le_mul_of_nonneg_right h2 hp.le
      rw [e] at h3 h4
      rw [hlrec]
      constructor
      · apply div_nonneg _ hb0.le
        linarith
      · gcongr
        linarith
  have hls : Summable (fun n : ℕ => ((n:ℝ) + 1) * l n) := by
    have hlt : ‖R⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hR
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hlt).add (summable_geometric_of_norm_lt_one hlt)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hl0 n).1) (fun n => ?_) (h1.mul_right (1 / b 0))
    calc _ ≤ ((n:ℝ)+1) * (R⁻¹ ^ n / b 0) := by gcongr; exact (hl0 n).2
      _ = _ := by ring
  have hD : ∀ n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, l ij.1 * b ij.2 = ((⌊R ^ n * q n⌋₊ + 1 : ℕ) : ℝ) * R⁻¹ ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp only [Nat.sub_self]
    change q n + _ = _
    rw [hlrec, div_mul_cancel₀ _ hb0.ne']
    push_cast; ring
  refine ⟨fun n => ⌊R ^ n * q n⌋₊ + 1, by simp, ?_, ?_⟩
  · refine (conv_moment l b (fun n => (hl0 n).1) hb hls hbs).congr (fun n => ?_)
    rw [hD]
  · intro n
    have e : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, u ij.1 * (((⌊R ^ ij.2 * q ij.2⌋₊ + 1 : ℕ) : ℝ) * R⁻¹ ^ ij.2)
        = coeff n (mk u * (mk l * mk b)) := by
      rw [coeff_mul]
      apply Finset.sum_congr rfl
      intro ij _
      rw [← hD, coeff_mk, coeff_mul]
      simp only [coeff_mk]
    rw [e, show mk u * (mk l * mk b) = mk l * (mk u * mk b) by ring, coeff_mul]
    apply Finset.sum_nonneg
    intro ij _
    rw [coeff_mk, coeff_mul]
    simp only [coeff_mk]
    exact mul_nonneg (hl0 _).1 (hub _)

open PowerSeries in
lemma ps_main (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
    (hneg : Summable fun n : ℕ => ((n:ℝ)+1) * max 0 (-u n))
    (hpos : ∀ w ∈ Set.Icc (0:ℝ) 1, 0 < ∑' n, u n * w^n) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ 0 < b 0 ∧ Summable (fun n : ℕ => ((n:ℝ)+1) * b n) ∧
      ∀ n : ℕ, 0 ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, u ij.1 * b ij.2 := by
  have hbd : ∀ (n : ℕ), ∀ w ∈ Set.Icc (0:ℝ) 1, ‖u n * w^n‖ ≤ |u n| := by
    intro n w hw
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw.1 n)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw.1 hw.2)
  have hcont : ContinuousOn (fun w : ℝ => ∑' n, u n * w^n) (Set.Icc 0 1) :=
    continuousOn_tsum (fun n => by fun_prop) hu hbd
  obtain ⟨w0, hw0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hcont
  set m0 := ∑' n, u n * w0^n with hm0
  have hm0pos : 0 < m0 := hpos w0 hw0
  have hle : ∀ w ∈ Set.Icc (0:ℝ) 1, m0 ≤ ∑' n, u n * w^n := fun w hw => hmin hw
  set ε := m0 / 3 with hε
  have hεpos : 0 < ε := by positivity
  have t1 := tendsto_sum_nat_add (fun n => |u n|)
  have t2 := tendsto_sum_nat_add (fun n : ℕ => ((n:ℝ)+1) * max 0 (-u n))
  obtain ⟨N, ⟨hN1, hN2⟩, hN⟩ := (((t1.eventually (gt_mem_nhds hεpos)).and
    (t2.eventually (gt_mem_nhds hεpos))).and (Filter.eventually_ge_atTop 1)).exists
  set r : ℕ → ℝ := fun n => if n < N then 0 else max 0 (-u n) with hr
  have hr0 : ∀ n, 0 ≤ r n := by
    intro n; simp only [hr]; split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hrs : Summable (fun n : ℕ => ((n:ℝ) + 1) * r n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hr0 n)) (fun n => ?_) hneg
    simp only [hr]; split_ifs
    · rw [mul_zero]; positivity
    · exact le_rfl
  have hrlt : ∑' n : ℕ, ((n:ℝ) + 1) * r n < ε := by
    rw [← hrs.sum_add_tsum_nat_add N]
    have e1 : ∑ i ∈ Finset.range N, ((i:ℝ) + 1) * r i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hr, Finset.mem_range.1 hi]
    have e2 : ∀ i : ℕ, r (i + N) = max 0 (-u (i+N)) := by
      intro i; simp [hr]
    rw [e1, zero_add]
    simp only [e2]
    exact hN2
  obtain ⟨g, hg0, hgpos, hgs, hginv⟩ := inv_mult r ε hεpos hr0 (by simp [hr]; intro h; omega) hrs hrlt
  set q : ℕ → ℝ := fun n => u n - if n = 0 then ε else 0 with hq
  have hqpos : ∀ w ∈ Set.Icc (0:ℝ) 1, ε ≤ ∑ j ∈ Finset.range N, q j * w ^ j := by
    intro w hw
    have hs : Summable (fun n => u n * w^n) := Summable.of_norm_bounded hu (fun n => hbd n w hw)
    have h1 := hle w hw
    rw [← hs.sum_add_tsum_nat_add N] at h1
    have h2 : ∑' i, u (i + N) * w^(i+N) ≤ ∑' i, |u (i+N)| := by
      apply Summable.tsum_le_tsum _ ((summable_nat_add_iff N).2 hs) ((summable_nat_add_iff N).2 hu)
      intro i
      exact (le_abs_self _).trans (hbd (i+N) w hw)
    have h3 : ∑ j ∈ Finset.range N, q j * w ^ j = ∑ j ∈ Finset.range N, u j * w ^ j - ε := by
      simp only [hq, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    rw [h3]
    have : m0 = 3 * ε := by rw [hε]; ring
    have h4 : ∑' i, |u (i+N)| < ε := hN1
    linarith
  obtain ⟨b, hb0, hbpos, hbs, hqb⟩ := poly_mult q N ε hεpos hqpos
  refine ⟨fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * g ij.2,
    fun n => Finset.sum_nonneg fun ij _ => mul_nonneg (hb0 _) (hg0 _), by simp; positivity,
    conv_moment b g hb0 hg0 hbs hgs, ?_⟩
  intro n
  set q' : ℕ → ℝ := fun n => if n < N then q n else 0 with hq'
  have hbg : ∀ n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * g ij.2 = coeff n (mk b * mk g) := by
    intro n; rw [coeff_mul]; simp only [coeff_mk]
  have hbg0 : ∀ n, 0 ≤ coeff n (mk b * mk g) := by
    intro n; rw [← hbg]; exact Finset.sum_nonneg fun ij _ => mul_nonneg (hb0 _) (hg0 _)
  have hge : ∀ n, coeff n (mk q' + (C ε - mk r)) ≤ u n := by
    intro n
    rw [map_add, map_sub, coeff_C, coeff_mk, coeff_mk]
    simp only [hq', hq, hr]
    by_cases h : n < N
    · simp [h]
    · have : n ≠ 0 := by omega
      simp only [h, if_false, this]
      have := le_max_right 0 (-u n)
      linarith
  have h1 : coeff n ((mk q' + (C ε - mk r)) * (mk b * mk g)) ≤
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, u ij.1 * ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal ij.2, b kl.1 * g kl.2 := by
    rw [coeff_mul]
    apply Finset.sum_le_sum
    intro ij _
    rw [hbg]
    exact mul_le_mul_of_nonneg_right (hge _) (hbg0 _)
  refine le_trans ?_ h1
  have e : (mk q' + (C ε - mk r)) * (mk b * mk g) = (mk q' * mk b) * mk g + mk b * ((C ε - mk r) * mk g) := by ring
  rw [e, hginv, mul_one, map_add, coeff_mk, coeff_mul]
  apply add_nonneg _ (hb0 n)
  apply Finset.sum_nonneg
  intro ij _
  rw [coeff_mk, coeff_mul]
  simp only [coeff_mk]
  exact mul_nonneg (hqb _) (hg0 _)

lemma le_one_of_fp {x : ℕ → ℝ} (hx : finiteProb x) (i : ℕ) : x i ≤ 1 :=
  le_hasSum hx.2.1 i (fun j _ => hx.1 j)

lemma mA_summable {x : ℕ → ℝ} (hx : finiteProb x) (t : ℝ) :
    Summable (fun i => if Real.exp (-t) ≤ x i then x i else 0) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hx.2.1.summable
  · split_ifs
    · exact hx.1 i
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact hx.1 i

lemma mA_nonneg {x : ℕ → ℝ} (hx : finiteProb x) (t : ℝ) : 0 ≤ massAbove x t := by
  apply tsum_nonneg
  intro i
  split_ifs
  · exact hx.1 i
  · exact le_rfl

lemma mA_le_one {x : ℕ → ℝ} (hx : finiteProb x) (t : ℝ) : massAbove x t ≤ 1 := by
  rw [← hx.2.1.tsum_eq]
  apply Summable.tsum_le_tsum _ (mA_summable hx t) hx.2.1.summable
  intro i
  split_ifs
  · exact le_rfl
  · exact hx.1 i

lemma mA_mono {x : ℕ → ℝ} (hx : finiteProb x) : Monotone (massAbove x) := by
  intro s t hst
  apply Summable.tsum_le_tsum _ (mA_summable hx s) (mA_summable hx t)
  intro i
  have : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (this.trans h1) h2
  · exact hx.1 i
  · exact le_rfl

lemma mA_neg {x : ℕ → ℝ} (hx : finiteProb x) {t : ℝ} (ht : t < 0) : massAbove x t = 0 := by
  have : ∀ i, (if Real.exp (-t) ≤ x i then x i else 0) = 0 := by
    intro i
    rw [if_neg]
    have h1 := le_one_of_fp hx i
    have h2 : 1 < Real.exp (-t) := Real.one_lt_exp_iff.2 (by linarith)
    linarith
  simp [massAbove, this]

lemma mA_right {x : ℕ → ℝ} (hx : finiteProb x) (t : ℝ) :
    ∃ η > 0, ∀ s, t ≤ s → s < t + η → massAbove x s = massAbove x t := by
  have hfin : {i | Real.exp (-(t+1)) ≤ x i}.Finite := by
    have := hx.2.1.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-(t+1))))
    rw [Filter.eventually_cofinite] at this
    simpa using this
  have h1 : ∀ᶠ s in nhdsWithin t (Set.Ioi t), ∀ i ∈ {i | Real.exp (-(t+1)) ≤ x i},
      (Real.exp (-s) ≤ x i → Real.exp (-t) ≤ x i) := by
    rw [Filter.eventually_all_finite hfin]
    intro i _
    by_cases h : Real.exp (-t) ≤ x i
    · exact Filter.Eventually.of_forall fun _ _ => h
    · push Not at h
      have hc : Filter.Tendsto (fun s : ℝ => Real.exp (-s)) (nhdsWithin t (Set.Ioi t)) (nhds (Real.exp (-t))) :=
        (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually (lt_mem_nhds h)] with s hs h2
      linarith
  obtain ⟨u, hu, hu2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hu' : t < u := hu
  refine ⟨min 1 (u - t), lt_min one_pos (by linarith), ?_⟩
  intro s hs1 hs2
  rcases hs1.eq_or_lt with rfl | hs1
  · rfl
  have a1 := min_le_left 1 (u-t)
  have a2 := min_le_right 1 (u-t)
  have h3 : ∀ i ∈ {i | Real.exp (-(t+1)) ≤ x i}, (Real.exp (-s) ≤ x i → Real.exp (-t) ≤ x i) :=
    hu2 ⟨hs1, by linarith⟩
  unfold massAbove
  congr 1
  ext i
  have h4 : Real.exp (-s) ≤ x i ↔ Real.exp (-t) ≤ x i := by
    constructor
    · intro h
      exact h3 i (le_trans (Real.exp_le_exp.2 (by linarith)) h) h
    · intro h
      exact le_trans (Real.exp_le_exp.2 (by linarith)) h
  simp only [h4]

lemma mA_ofReal {x : ℕ → ℝ} (hx : finiteProb x) (t : ℝ) :
    ENNReal.ofReal (massAbove x t) = ∑' i, ENNReal.ofReal (if Real.exp (-t) ≤ x i then x i else 0) := by
  rw [massAbove, ENNReal.ofReal_tsum_of_nonneg _ (mA_summable hx t)]
  intro i
  split_ifs
  · exact hx.1 i
  · exact le_rfl

/-- tail is integrable with integral the entropy -/
lemma tail_lint {x : ℕ → ℝ} (hx : finiteProb x) :
    ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (1 - massAbove x t) = ENNReal.ofReal (entropyOf x) := by
  have h1 : ∀ t, ENNReal.ofReal (1 - massAbove x t) = ∑' i, ENNReal.ofReal (if x i < Real.exp (-t) then x i else 0) := by
    intro t
    have hs : Summable (fun i => if x i < Real.exp (-t) then x i else 0) := by
      refine (hx.2.1.summable.sub (mA_summable hx t)).congr (fun i => ?_)
      by_cases h : x i < Real.exp (-t)
      · simp [h, not_le.2 h]
      · simp [h, not_lt.1 h]
    rw [← ENNReal.ofReal_tsum_of_nonneg _ hs]
    · congr 1
      rw [massAbove, ← hx.2.1.tsum_eq, ← hx.2.1.summable.tsum_sub (mA_summable hx t)]
      congr 1
      ext i
      by_cases h : x i < Real.exp (-t)
      · simp [h, not_le.2 h]
      · simp [h, not_lt.1 h]
    · intro i
      split_ifs
      · exact hx.1 i
      · exact le_rfl
  simp_rw [h1]
  rw [MeasureTheory.lintegral_tsum]
  · rw [entropyOf, ENNReal.ofReal_tsum_of_nonneg (fun i => Real.negMulLog_nonneg (hx.1 i) (le_one_of_fp hx i)) hx.2.2]
    congr 1
    ext i
    rcases (hx.1 i).eq_or_lt with h | h
    · simp [← h]
    · have e : ∀ t ∈ Set.Ioi (0:ℝ), ENNReal.ofReal (if x i < Real.exp (-t) then x i else 0) =
          (Set.Iio (-Real.log (x i))).indicator (fun _ => ENNReal.ofReal (x i)) t := by
        intro t _
        have : x i < Real.exp (-t) ↔ t ∈ Set.Iio (-Real.log (x i)) := by
          rw [← Real.log_lt_iff_lt_exp h, Set.mem_Iio]
          constructor <;> intro h <;> linarith
        by_cases h2 : t ∈ Set.Iio (-Real.log (x i))
        · rw [if_pos (this.2 h2), Set.indicator_of_mem h2]
        · rw [if_neg (fun h3 => h2 (this.1 h3)), Set.indicator_of_notMem h2, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, setLIntegral_const, Set.inter_comm, Set.Ioi_inter_Iio,
        Real.volume_Ioo, ← ENNReal.ofReal_mul h.le]
      congr 1
      rw [Real.negMulLog]; ring
  · intro i
    apply Measurable.aemeasurable
    apply Measurable.ennreal_ofReal
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const

lemma tail_int {x : ℕ → ℝ} (hx : finiteProb x) :
    IntegrableOn (fun t => 1 - massAbove x t) (Set.Ioi 0) := by
  refine ⟨(measurable_const.sub (mA_mono hx).measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun t => sub_nonneg.2 (mA_le_one hx t)), tail_lint hx]
  exact ENNReal.ofReal_lt_top

lemma entropy_nonneg {x : ℕ → ℝ} (hx : finiteProb x) : 0 ≤ entropyOf x :=
  tsum_nonneg fun i => Real.negMulLog_nonneg (hx.1 i) (le_one_of_fp hx i)

lemma tail_integral {x : ℕ → ℝ} (hx : finiteProb x) :
    ∫ t in Set.Ioi (0:ℝ), (1 - massAbove x t) = entropyOf x := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => sub_nonneg.2 (mA_le_one hx t))
    (tail_int hx).1, tail_lint hx, ENNReal.toReal_ofReal (entropy_nonneg hx)]

lemma laplace {x : ℕ → ℝ} (hx : finiteProb x) {u : ℝ} (hu : 0 < u) :
    ∫ t in Set.Ioi (0:ℝ), Real.exp (-u * t) * massAbove x t = (∑' i, x i ^ (1 + u)) / u := by
  have hint : ∀ i, IntegrableOn (fun t : ℝ => Real.exp (-u * t) * (if Real.exp (-t) ≤ x i then x i else 0)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0:ℝ), Real.exp (-u * t) * (if Real.exp (-t) ≤ x i then x i else 0) = x i ^ (1+u) / u := by
    intro i
    rcases (hx.1 i).eq_or_lt with h | h
    · simp [← h, Real.zero_rpow (by linarith : 1 + u ≠ 0)]
    · have hl : Real.log (x i) ≤ 0 := Real.log_nonpos h.le (le_one_of_fp hx i)
      have e : (fun t : ℝ => Real.exp (-u * t) * (if Real.exp (-t) ≤ x i then x i else 0)) =
          (Set.Ici (-Real.log (x i))).indicator (fun t => Real.exp (-u * t) * x i) := by
        ext t
        have : Real.exp (-t) ≤ x i ↔ t ∈ Set.Ici (-Real.log (x i)) := by
          rw [← Real.le_log_iff_exp_le h, Set.mem_Ici]
          constructor <;> intro h <;> linarith
        by_cases h2 : t ∈ Set.Ici (-Real.log (x i))
        · rw [if_pos (this.2 h2), Set.indicator_of_mem h2]
        · rw [if_neg (fun h3 => h2 (this.1 h3)), Set.indicator_of_notMem h2, mul_zero]
      have hi : IntegrableOn (fun t => Real.exp (-u * t) * x i) (Set.Ici (-Real.log (x i))) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_exp_mul_Ioi (by linarith : -u < 0) _).mul_const _
      rw [e]
      refine ⟨((integrable_indicator_iff measurableSet_Ici).2 hi).integrableOn, ?_⟩
      have e3 : ∫ t in Set.Ioi (0:ℝ), (Set.Ici (-Real.log (x i))).indicator (fun t => Real.exp (-u * t) * x i) t
         = ∫ t in Set.Ioi (-Real.log (x i)), Real.exp (-u * t) * x i := by
        rw [← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ici, Set.Ici_inter_Ici,
          sup_eq_right.2 (by linarith : (0:ℝ) ≤ -Real.log (x i)), integral_Ici_eq_integral_Ioi]
      rw [e3, integral_mul_const, integral_exp_mul_Ioi (by linarith : -u < 0), Real.rpow_add h, Real.rpow_one,
        Real.rpow_def_of_pos h]
      have : -u * -Real.log (x i) = Real.log (x i) * u := by ring
      rw [this]
      field_simp
  have hnn : ∀ i t, 0 ≤ Real.exp (-u * t) * (if Real.exp (-t) ≤ x i then x i else 0) := by
    intro i t
    apply mul_nonneg (Real.exp_pos _).le
    split_ifs
    · exact hx.1 i
    · exact le_rfl
  have hs : Summable (fun i => x i ^ (1+u) / u) := by
    apply Summable.div_const
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hx.1 i) _) (fun i => ?_) hx.2.1.summable
    have := Real.rpow_le_rpow_of_exponent_ge' (hx.1 i) (le_one_of_fp hx i) zero_le_one (by linarith : (1:ℝ) ≤ 1 + u)
    rwa [Real.rpow_one] at this
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioi (0:ℝ)))
    (fun i => (hint i).1) (by
      refine hs.congr (fun i => ?_)
      rw [← (hint i).2]
      congr 1; ext t
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn i t)])
  have h2 := h.tsum_eq
  simp only [(hint _).2] at h2
  rw [tsum_div_const] at h2
  rw [h2]
  congr 1; ext t
  rw [massAbove, tsum_mul_left]

lemma atom_lint (z t : ℝ) (hz : 0 ≤ z) :
    ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (if Real.exp (s - t) ≤ z then z else 0)
      = ENNReal.ofReal (max (z - Real.exp (-t)) 0) := by
  rcases hz.eq_or_lt with h | h
  · have : ∀ s : ℝ, ¬ (Real.exp (s - t) ≤ 0) := fun s => not_le.2 (Real.exp_pos _)
    rw [← h]
    have h2 : max (0 - Real.exp (-t)) 0 = 0 := max_eq_right (by linarith [Real.exp_pos (-t)])
    rw [h2]
    simp [this]
  · set L := t + Real.log z with hL
    have e : ∀ s ∈ Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (if Real.exp (s - t) ≤ z then z else 0)
        = (Set.Iic L).indicator (fun s => ENNReal.ofReal (Real.exp (-s) * z)) s := by
      intro s _
      have : Real.exp (s - t) ≤ z ↔ s ∈ Set.Iic L := by
        rw [← Real.le_log_iff_exp_le h, Set.mem_Iic]
        constructor <;> intro h <;> linarith
      by_cases h2 : s ∈ Set.Iic L
      · rw [if_pos (this.2 h2), Set.indicator_of_mem h2, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · rw [if_neg (fun h3 => h2 (this.1 h3)), Set.indicator_of_notMem h2, ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    have hzL : Real.exp (-L) * z = Real.exp (-t) := by
      rw [hL, neg_add, Real.exp_add, Real.exp_neg (Real.log z), Real.exp_log h]
      field_simp
    rcases le_total L 0 with h0 | h0
    · rw [Set.Ioc_eq_empty (not_lt.2 h0)]
      have : 1 ≤ Real.exp (-L) := Real.one_le_exp (by linarith)
      rw [max_eq_right (by nlinarith)]
      simp
    · have hint : IntegrableOn (fun s => Real.exp (-s) * z) (Set.Ioc 0 L) :=
        (Continuous.integrableOn_Ioc (by fun_prop))
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun s => by positivity)]
      congr 1
      rw [← intervalIntegral.integral_of_le h0, intervalIntegral.integral_mul_const]
      have : ∫ s in (0:ℝ)..L, Real.exp (-s) = 1 - Real.exp (-L) := by
        rw [intervalIntegral.integral_comp_neg (fun s => Real.exp s), integral_exp]; simp
      rw [this]
      have : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [max_eq_left (by nlinarith)]
      linarith

lemma excess_rep {x c : ℕ → ℝ} (hx : finiteProb x) (hc : finiteProb c) (t : ℝ) :
    ENNReal.ofReal (excess x c (Real.exp (-t))) = ∑' j, ∫⁻ s in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (c j) * ENNReal.ofReal (massAbove x (t - (s + -Real.log (c j))))) := by
  have hs : Summable (fun ij : ℕ × ℕ => max (x ij.1 * c ij.2 - Real.exp (-t)) 0) := by
    refine Summable.of_nonneg_of_le (fun i => le_max_right _ _) (fun ij => ?_)
      (hx.2.1.summable.mul_of_nonneg hc.2.1.summable hx.1 hc.1)
    have : 0 ≤ x ij.1 * c ij.2 := mul_nonneg (hx.1 _) (hc.1 _)
    exact max_le (by linarith [Real.exp_pos (-t)]) this
  rw [excess, ENNReal.ofReal_tsum_of_nonneg (fun i => le_max_right _ _) hs, ENNReal.tsum_prod', ENNReal.tsum_comm]
  congr 1; ext j
  have hm : ∀ i, Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (c j) *
      ENNReal.ofReal (if Real.exp (-(t - (s + -Real.log (c j)))) ≤ x i then x i else 0))) := by
    intro i
    have h1 : Measurable (fun s : ℝ => if Real.exp (-(t - (s + -Real.log (c j)))) ≤ x i then x i else 0) :=
      Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
    exact (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-s))).mul (h1.ennreal_ofReal.const_mul _)
  have e : ∀ s : ℝ, ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (c j) * ENNReal.ofReal (massAbove x (t - (s + -Real.log (c j)))))
     = ∑' i, ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (c j) *
      ENNReal.ofReal (if Real.exp (-(t - (s + -Real.log (c j)))) ≤ x i then x i else 0)) := by
    intro s
    rw [mA_ofReal hx, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  simp_rw [e]
  rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
  congr 1; ext i
  rw [← atom_lint _ _ (mul_nonneg (hx.1 i) (hc.1 j))]
  congr 1; ext s
  congr 1
  rw [← ENNReal.ofReal_mul (hc.1 j)]
  congr 1
  rcases (hc.1 j).eq_or_lt with h | h
  · simp [← h]
  · have e1 : Real.exp (-(t - (s + -Real.log (c j)))) = Real.exp (s - t) / c j := by
      rw [show -(t - (s + -Real.log (c j))) = (s - t) - Real.log (c j) by ring, Real.exp_sub, Real.exp_log h]
    have e2 : Real.exp (-(t - (s + -Real.log (c j)))) ≤ x i ↔ Real.exp (s - t) ≤ x i * c j := by
      rw [e1, div_le_iff₀ h]
    by_cases h3 : Real.exp (s - t) ≤ x i * c j
    · rw [if_pos h3, if_pos (e2.2 h3), mul_comm]
    · rw [if_neg h3, if_neg (fun h4 => h3 (e2.1 h4)), mul_zero]

noncomputable def Jf (x : ℕ → ℝ) (s : ℝ) : ENNReal := (Set.Ici (0:ℝ)).indicator (fun s => ENNReal.ofReal (1 - massAbove x s)) s

noncomputable def Sf (x : ℕ → ℝ) (v t : ℝ) : ENNReal :=
  ENNReal.ofReal (if 2 * v < t then t * (massAbove x t - massAbove x (t - v)) else 0)

lemma Sf_bound {x : ℕ → ℝ} (hx : finiteProb x) {v : ℝ} (hv : 0 ≤ v) :
    ∫⁻ t in Set.Ioi (0:ℝ), Sf x v t ≤ ENNReal.ofReal (2 * entropyOf x * v) := by
  have h1 : ∀ t ∈ Set.Ioi (0:ℝ), Sf x v t ≤ ∑' i, (Set.Ico (-Real.log (x i)) (-Real.log (x i) + v)).indicator
      (fun _ => ENNReal.ofReal (2 * Real.negMulLog (x i))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    unfold Sf
    split_ifs with h
    · rw [massAbove, massAbove, ← (mA_summable hx t).tsum_sub (mA_summable hx (t-v)), ← tsum_mul_left]
      have hexp : Real.exp (-t) ≤ Real.exp (-(t-v)) := Real.exp_le_exp.2 (by linarith)
      rw [ENNReal.ofReal_tsum_of_nonneg]
      · apply ENNReal.tsum_le_tsum
        intro i
        by_cases h1 : Real.exp (-t) ≤ x i
        · by_cases h2 : Real.exp (-(t-v)) ≤ x i
          · rw [if_pos h1, if_pos h2]; simp
          · have hxi : 0 < x i := lt_of_lt_of_le (Real.exp_pos _) h1
            rw [if_pos h1, if_neg h2]
            have h3 := (Real.le_log_iff_exp_le hxi).2 h1
            have h4 := (Real.log_lt_iff_lt_exp hxi).2 (not_le.1 h2)
            rw [Set.indicator_of_mem (by constructor <;> linarith)]
            apply ENNReal.ofReal_le_ofReal
            rw [Real.negMulLog]
            nlinarith
        · rw [if_neg h1, if_neg (fun h2 => h1 (hexp.trans h2))]
          simp
      · intro i
        apply mul_nonneg ht0.le
        split_ifs with h1 h2 h2
        · simp
        · simpa using hx.1 i
        · exact absurd (hexp.trans h2) h1
        · simp
      · exact ((mA_summable hx t).sub (mA_summable hx (t-v))).mul_left t
    · simp
  refine (setLIntegral_mono' measurableSet_Ioi h1).trans ?_
  rw [lintegral_tsum (fun i => (measurable_const.indicator measurableSet_Ico).aemeasurable)]
  have h2 : ∀ i, ∫⁻ t in Set.Ioi (0:ℝ), (Set.Ico (-Real.log (x i)) (-Real.log (x i) + v)).indicator
      (fun _ => ENNReal.ofReal (2 * Real.negMulLog (x i))) t ≤ ENNReal.ofReal (2 * v * Real.negMulLog (x i)) := by
    intro i
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by have := Real.negMulLog_nonneg (hx.1 i) (le_one_of_fp hx i); positivity)]
    apply le_of_eq; congr 1; ring
  refine (ENNReal.tsum_le_tsum h2).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (by positivity) (Real.negMulLog_nonneg (hx.1 i) (le_one_of_fp hx i))) (hx.2.2.mul_left _), tsum_mul_left]
  apply le_of_eq; congr 1; rw [entropyOf]; ring

noncomputable def Gf (x : ℕ → ℝ) (v t : ℝ) : ENNReal :=
  ENNReal.ofReal (2 * v) * (ENNReal.ofReal (1 - massAbove x t) + Jf x (t - v)) + Sf x v t

lemma Gf_bound {x : ℕ → ℝ} (hx : finiteProb x) {v : ℝ} (hv : 0 ≤ v) :
    ∫⁻ t in Set.Ioi (0:ℝ), Gf x v t ≤ ENNReal.ofReal (6 * entropyOf x * v) := by
  have hm := (mA_mono hx).measurable
  have hJ : Measurable (Jf x) := by
    unfold Jf
    exact (by fun_prop : Measurable fun s => ENNReal.ofReal (1 - massAbove x s)).indicator measurableSet_Ici
  unfold Gf
  have hJ' : Measurable (fun t => Jf x (t - v)) := hJ.comp (by fun_prop)
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), tail_lint hx]
  have h1 : ∫⁻ t in Set.Ioi (0:ℝ), Jf x (t - v) ≤ ENNReal.ofReal (entropyOf x) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_sub_right_eq_self (fun t => Jf x t) v]
    unfold Jf
    rw [lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm, tail_lint hx]
  have hH := entropy_nonneg hx
  calc _ ≤ ENNReal.ofReal (2 * v) * (ENNReal.ofReal (entropyOf x) + ENNReal.ofReal (entropyOf x)) +
        ENNReal.ofReal (2 * entropyOf x * v) := by
        gcongr
        exact Sf_bound hx hv
    _ = _ := by
        rw [← ENNReal.ofReal_add hH hH, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma diff_le {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    ENNReal.ofReal t * ENNReal.ofReal |(massAbove y t - massAbove x t) - (massAbove y (t-v) - massAbove x (t-v))|
      ≤ Gf x v t + Gf y v t := by
  rw [← ENNReal.ofReal_mul ht.le]
  have a1 := mA_mono hx (by linarith : t - v ≤ t)
  have a2 := mA_mono hy (by linarith : t - v ≤ t)
  by_cases h : 2 * v < t
  · have : ENNReal.ofReal (t * |(massAbove y t - massAbove x t) - (massAbove y (t-v) - massAbove x (t-v))|) ≤ Sf x v t + Sf y v t := by
      unfold Sf
      rw [if_pos h, if_pos h, ← ENNReal.ofReal_add (mul_nonneg ht.le (by linarith)) (mul_nonneg ht.le (by linarith)), ← mul_add]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ ht.le
      rw [abs_le]; constructor <;> linarith
    refine this.trans ?_
    unfold Gf
    exact add_le_add le_add_self le_add_self
  · push Not at h
    have b1 := mA_le_one hx t
    have b2 := mA_le_one hy t
    have b3 := mA_le_one hx (t-v)
    have b4 := mA_le_one hy (t-v)
    have key : ENNReal.ofReal |massAbove y (t-v) - massAbove x (t-v)| ≤ Jf x (t-v) + Jf y (t-v) := by
      by_cases h0 : 0 ≤ t - v
      · unfold Jf
        rw [Set.indicator_of_mem (Set.mem_Ici.2 h0), Set.indicator_of_mem (Set.mem_Ici.2 h0),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_le]; constructor <;> linarith
      · push Not at h0
        rw [mA_neg hx h0, mA_neg hy h0]; simp
    have key2 : ENNReal.ofReal |massAbove y t - massAbove x t| ≤ ENNReal.ofReal (1 - massAbove x t) + ENNReal.ofReal (1 - massAbove y t) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ ENNReal.ofReal (2 * v * (|massAbove y t - massAbove x t| + |massAbove y (t-v) - massAbove x (t-v)|)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul h (abs_sub _ _) (abs_nonneg _) (by positivity)
      _ = ENNReal.ofReal (2*v) * (ENNReal.ofReal |massAbove y t - massAbove x t| + ENNReal.ofReal |massAbove y (t-v) - massAbove x (t-v)|) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      _ ≤ ENNReal.ofReal (2*v) * ((ENNReal.ofReal (1 - massAbove x t) + ENNReal.ofReal (1 - massAbove y t)) + (Jf x (t-v) + Jf y (t-v))) := by
          gcongr
      _ = ENNReal.ofReal (2*v) * (ENNReal.ofReal (1 - massAbove x t) + Jf x (t-v)) + ENNReal.ofReal (2*v) * (ENNReal.ofReal (1 - massAbove y t) + Jf y (t-v)) := by ring
      _ ≤ _ := by unfold Gf; exact add_le_add le_self_add le_self_add

noncomputable def nuj (c : ℕ → ℝ) (j : ℕ) : Measure ℝ :=
  ENNReal.ofReal (c j) • ((volume.restrict (Set.Ioi (0:ℝ))).withDensity (fun s => ENNReal.ofReal (Real.exp (-s)))).map (fun s => s + -Real.log (c j))

lemma nuj_lint (c : ℕ → ℝ) (j : ℕ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ v, f v ∂(nuj c j) = ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (c j) * f (s + -Real.log (c j))) := by
  have hf' : Measurable (fun s => f (s + -Real.log (c j))) := hf.comp (by fun_prop)
  rw [nuj, lintegral_smul_measure, lintegral_map hf (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf', smul_eq_mul, ← lintegral_const_mul _ (by fun_prop)]
  congr 1; ext s
  simp only [Pi.mul_apply]
  ring

lemma exp_lint : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-s)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0) (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

set_option maxHeartbeats 1000000 in
lemma necessity {x y c : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) (hc : finiteProb c)
    (h : ∀ p : ℝ, 0 ≤ p → excess x c p ≤ excess y c p) :
    IntegrableOn (fun t : ℝ => t * max 0 (massAbove x t - massAbove y t)) (Set.Ioi 0) := by
  have mx := (mA_mono hx).measurable
  have my := (mA_mono hy).measurable
  set ν : Measure ℝ := Measure.sum (nuj c) with hν
  have hνl : ∀ f : ℝ → ENNReal, Measurable f → ∫⁻ v, f v ∂ν = ∑' j, ∫⁻ s in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (c j) * f (s + -Real.log (c j))) := by
    intro f hf
    rw [hν, lintegral_sum_measure]
    congr 1; ext j
    exact nuj_lint c j hf
  have hc1 : ∑' j, ENNReal.ofReal (c j) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hc.1 hc.2.1.summable, hc.2.1.tsum_eq, ENNReal.ofReal_one]
  have hν1 : ν Set.univ = 1 := by
    rw [← lintegral_one, hνl _ measurable_const]
    simp only [mul_one]
    simp_rw [lintegral_mul_const _ (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-s))), exp_lint, one_mul]
    exact hc1
  haveI : IsProbabilityMeasure ν := ⟨hν1⟩
  set K : ℝ → ℝ → ENNReal := fun t v => ENNReal.ofReal |(massAbove y t - massAbove x t) - (massAbove y (t-v) - massAbove x (t-v))| with hK
  have hKm : Measurable (Function.uncurry K) := by
    simp only [hK, Function.uncurry_def]
    fun_prop
  have hKt : ∀ t, Measurable (K t) := fun t => hKm.comp measurable_prodMk_left
  have hrep : ∀ {w : ℕ → ℝ}, finiteProb w → ∀ t, ENNReal.ofReal (excess w c (Real.exp (-t))) = ∫⁻ v, ENNReal.ofReal (massAbove w (t - v)) ∂ν := by
    intro w hw t
    have := (mA_mono hw).measurable
    rw [hνl _ (by fun_prop), excess_rep hw hc]
  have hpt : ∀ t, ENNReal.ofReal (max 0 (massAbove x t - massAbove y t)) ≤ ∫⁻ v, K t v ∂ν := by
    intro t
    have h1 : ∀ v, ENNReal.ofReal (massAbove x t) + ENNReal.ofReal (massAbove y (t-v)) ≤
        (ENNReal.ofReal (massAbove y t) + ENNReal.ofReal (massAbove x (t-v))) + K t v := by
      intro v
      simp only [hK]
      have p1 := mA_nonneg hx t
      have p2 := mA_nonneg hy t
      have p3 := mA_nonneg hx (t-v)
      have p4 := mA_nonneg hy (t-v)
      rw [← ENNReal.ofReal_add p1 p4, ← ENNReal.ofReal_add p2 p3, ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have := neg_abs_le ((massAbove y t - massAbove x t) - (massAbove y (t-v) - massAbove x (t-v)))
      linarith
    have h2 := lintegral_mono (μ := ν) h1
    rw [lintegral_add_left measurable_const, lintegral_add_left (by fun_prop), lintegral_add_left measurable_const,
      ← hrep hx, ← hrep hy, lintegral_const, lintegral_const, hν1, mul_one, mul_one] at h2
    have h3 := ENNReal.ofReal_le_ofReal (h (Real.exp (-t)) (Real.exp_pos _).le)
    have h4 : ENNReal.ofReal (massAbove x t) + ENNReal.ofReal (excess y c (Real.exp (-t))) ≤
        (ENNReal.ofReal (massAbove y t) + ∫⁻ v, K t v ∂ν) + ENNReal.ofReal (excess y c (Real.exp (-t))) := by
      refine h2.trans ?_
      rw [add_right_comm]
      gcongr
    have h5 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h4
    have h6 : ENNReal.ofReal (max 0 (massAbove x t - massAbove y t)) = ENNReal.ofReal (massAbove x t - massAbove y t) := by
      rcases le_total 0 (massAbove x t - massAbove y t) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    rw [h6, ENNReal.ofReal_sub _ (mA_nonneg hy t)]
    exact tsub_le_iff_left.2 h5
  have hm : Measurable (fun t : ℝ => t * max 0 (massAbove x t - massAbove y t)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht =>
    mul_nonneg (le_of_lt ht) (le_max_left _ _)))]
  set C := 6 * entropyOf x + 6 * entropyOf y with hC
  have hC0 : 0 ≤ C := by have := entropy_nonneg hx; have := entropy_nonneg hy; positivity
  have hshift : ∀ v, 0 ≤ v → ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal t * K t v ≤ ENNReal.ofReal (C * v) := by
    intro v hv
    refine (setLIntegral_mono' measurableSet_Ioi (fun t ht => diff_le hx hy hv ht)).trans ?_
    have hGm : Measurable (fun t => Gf x v t) := by
      unfold Gf Sf Jf
      have h1 : Measurable (fun t => (Set.Ici (0:ℝ)).indicator (fun s => ENNReal.ofReal (1 - massAbove x s)) (t - v)) :=
        ((by fun_prop : Measurable fun s => ENNReal.ofReal (1 - massAbove x s)).indicator measurableSet_Ici).comp (by fun_prop)
      have h2 : Measurable (fun t => if 2 * v < t then t * (massAbove x t - massAbove x (t - v)) else 0) :=
        Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
      fun_prop
    rw [lintegral_add_left hGm]
    refine (add_le_add (Gf_bound hx hv) (Gf_bound hy hv)).trans ?_
    have := entropy_nonneg hx
    have := entropy_nonneg hy
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq; congr 1; rw [hC]; ring
  calc ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (t * max 0 (massAbove x t - massAbove y t))
      ≤ ∫⁻ t in Set.Ioi (0:ℝ), ∫⁻ v, ENNReal.ofReal t * K t v ∂ν := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        rw [ENNReal.ofReal_mul (le_of_lt ht), lintegral_const_mul _ (hKt t)]
        gcongr
        exact hpt t
    _ = ∫⁻ v, (∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal t * K t v) ∂ν := by
        apply lintegral_lintegral_swap
        apply Measurable.aemeasurable
        have : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * (Function.uncurry K) p) := by fun_prop
        exact this
    _ ≤ ∑' j, ENNReal.ofReal (C * (4 * c j + Real.negMulLog (c j))) := by
        have hm2 : Measurable (fun v => ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal t * K t v) := by
          apply Measurable.lintegral_prod_left'
            (f := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * (Function.uncurry K) p)
          fun_prop
        rw [hνl _ hm2]
        apply ENNReal.tsum_le_tsum
        intro j
        have hl : 0 ≤ -Real.log (c j) := by
          have := Real.log_nonpos (hc.1 j) (le_one_of_fp hc j)
          linarith
        have hcj := hc.1 j
        calc _ ≤ ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (C * c j * (2 * Real.exp (-(1/2) * s)) + C * (c j * -Real.log (c j)) * Real.exp (-1 * s)) := by
              apply setLIntegral_mono' measurableSet_Ioi
              intro s hs
              have hs0 : 0 < s := hs
              refine (mul_le_mul_right (mul_le_mul_right (hshift _ (by linarith)) _) _).trans ?_
              rw [← ENNReal.ofReal_mul hcj, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
              apply ENNReal.ofReal_le_ofReal
              have h1 : Real.exp (-s) * s ≤ 2 * Real.exp (-(1/2)*s) := by
                have h2 := Real.add_one_le_exp (s/2)
                have h3 : Real.exp (-(1/2)*s) = Real.exp (-s) * Real.exp (s/2) := by rw [← Real.exp_add]; congr 1; ring
                rw [h3]
                nlinarith [Real.exp_pos (-s)]
              have h4 : 0 ≤ C * c j := by positivity
              have h5 := mul_le_mul_of_nonneg_left h1 h4
              have h6 : Real.exp (-1 * s) = Real.exp (-s) := by congr 1; ring
              rw [h6]
              nlinarith
          _ = _ := by
              have i1 : IntegrableOn (fun s => C * c j * (2 * Real.exp (-(1/2) * s))) (Set.Ioi 0) :=
                ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 2).const_mul _
              have i2 : IntegrableOn (fun s => C * (c j * -Real.log (c j)) * Real.exp (-1 * s)) (Set.Ioi 0) :=
                (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
              have i3 : IntegrableOn (fun s => C * c j * (2 * Real.exp (-(1/2) * s)) + C * (c j * -Real.log (c j)) * Real.exp (-1 * s)) (Set.Ioi 0) := i1.add i2
              rw [← ofReal_integral_eq_lintegral_ofReal i3 (Filter.Eventually.of_forall fun s => by
                have : 0 ≤ c j * -Real.log (c j) := mul_nonneg hcj hl
                positivity)]
              congr 1
              rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
                integral_exp_mul_Ioi (by norm_num), integral_exp_mul_Ioi (by norm_num), Real.negMulLog]
              simp; ring
    _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg]
        · exact ENNReal.ofReal_lt_top
        · intro j
          have := hc.1 j
          have := Real.negMulLog_nonneg (hc.1 j) (le_one_of_fp hc j)
          positivity
        · exact ((hc.2.1.summable.mul_left 4).add hc.2.2).mul_left C

lemma tail_int' {x : ℕ → ℝ} (hx : finiteProb x) (a : ℝ) :
    IntegrableOn (fun t => 1 - massAbove x t) (Set.Ioi a) := by
  rcases le_total 0 a with h | h
  · exact (tail_int hx).mono_set (Set.Ioi_subset_Ioi h)
  · rw [← Set.Ioc_union_Ioi_eq_Ioi h]
    refine IntegrableOn.union ?_ (tail_int hx)
    have : Antitone (fun t => 1 - massAbove x t) := fun s t hst => by
      have := mA_mono hx hst
      simp only; linarith
    exact (this.intervalIntegrable (μ := volume) (a := a) (b := 0)).1

lemma var_bound {x : ℕ → ℝ} (hx : finiteProb x) (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun t => massAbove x (t + δ) - massAbove x t) (Set.Ioi a) ∧
    ∫ t in Set.Ioi a, (massAbove x (t + δ) - massAbove x t) ≤ δ := by
  have hp : (fun t : ℝ => t + δ) ⁻¹' (Set.Ioi (a + δ)) = Set.Ioi a := by ext t; simp
  have hmp := measurePreserving_add_right (volume : Measure ℝ) δ
  have hem := measurableEmbedding_addRight δ
  have h1 := hmp.setIntegral_preimage_emb hem (fun t => 1 - massAbove x t) (Set.Ioi (a+δ))
  have i1 : IntegrableOn (fun t => 1 - massAbove x (t + δ)) (Set.Ioi a) := by
    have := (hmp.integrableOn_comp_preimage hem (f := fun t => 1 - massAbove x t) (s := Set.Ioi (a+δ))).2 (tail_int' hx _)
    rw [hp] at this
    exact this
  rw [hp] at h1
  have i0 := tail_int' hx a
  have e : (fun t => massAbove x (t + δ) - massAbove x t) = fun t => (1 - massAbove x t) - (1 - massAbove x (t+δ)) := by
    ext t; ring
  rw [e]
  refine ⟨i0.sub i1, ?_⟩
  rw [integral_sub i0 i1, h1]
  have i2 : IntegrableOn (fun t => 1 - massAbove x t) (Set.Ioc a (a+δ)) := i0.mono_set Set.Ioc_subset_Ioi_self
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : a ≤ a + δ), setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i2 (tail_int' hx _)]
  have : ∫ t in Set.Ioc a (a+δ), (1 - massAbove x t) ≤ ∫ t in Set.Ioc a (a+δ), (1:ℝ) := by
    apply setIntegral_mono_on i2 (by simp) measurableSet_Ioc
    intro t _
    linarith [mA_nonneg hx t]
  simp at this
  rcases this with h | h <;> linarith

lemma exp_mul_int {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) {u a : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    IntegrableOn (fun t => Real.exp (-u * t) * f t) (Set.Ioi a) := by
  have hf' := hf.mono_set (Set.Ioi_subset_Ioi ha)
  refine Integrable.mono' hf'.norm ((by fun_prop : Measurable fun t : ℝ => Real.exp (-u*t)).aestronglyMeasurable.mul hf'.1) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : a < t := ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-u * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact mul_le_of_le_one_left (norm_nonneg _) this

lemma U_int {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) :
    IntegrableOn (fun t => massAbove y t - massAbove x t) (Set.Ioi 0) := by
  refine ((tail_int hx).sub (tail_int hy)).congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply]; ring

lemma J_pos {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) (he : entropyOf y < entropyOf x)
    (hp : ∀ s : ℝ, 1 < s → (∑' i, x i ^ s) < ∑' i, y i ^ s) {u : ℝ} (hu : 0 ≤ u) :
    0 < ∫ t in Set.Ioi (0:ℝ), Real.exp (-u * t) * (massAbove y t - massAbove x t) := by
  rcases hu.eq_or_lt with h | h
  · subst h
    have e : ∫ t in Set.Ioi (0:ℝ), Real.exp (-0 * t) * (massAbove y t - massAbove x t)
        = ∫ t in Set.Ioi (0:ℝ), ((1 - massAbove x t) - (1 - massAbove y t)) := by
      congr 1; ext t; simp
    rw [e, integral_sub (tail_int hx) (tail_int hy), tail_integral hx, tail_integral hy]
    linarith
  · have hi : ∀ {w : ℕ → ℝ}, finiteProb w → IntegrableOn (fun t => Real.exp (-u * t) * massAbove w t) (Set.Ioi 0) := by
      intro w hw
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -u < 0) 0)
        ((by fun_prop : Measurable fun t : ℝ => Real.exp (-u*t)).mul (mA_mono hw).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mA_nonneg hw t))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (mA_le_one hw t)
    simp_rw [mul_sub]
    rw [integral_sub (hi hy) (hi hx), laplace hx h, laplace hy h, ← sub_div]
    exact div_pos (sub_pos.2 (hp _ (by linarith))) h

lemma J_from {x y : ℕ → ℝ} {a0 : ℝ} (ha : 0 ≤ a0)
    (hz : ∀ t < a0, massAbove y t = massAbove x t) (hz0 : massAbove y a0 ≠ massAbove x a0 ∨ True) (u : ℝ) :
    ∫ t in Set.Ioi (0:ℝ), Real.exp (-u * t) * (massAbove y t - massAbove x t) =
    ∫ t in Set.Ici a0, Real.exp (-u * t) * (massAbove y t - massAbove x t) := by
  rw [← integral_Ici_eq_integral_Ioi]
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ici (Set.Ici_subset_Ici.2 ha)
  intro t ht
  have : t < a0 := not_le.1 ht.2
  rw [hz t this]; simp

lemma first_point {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) (he : entropyOf y < entropyOf x)
    (hp : ∀ s : ℝ, 1 < s → (∑' i, x i ^ s) < ∑' i, y i ^ s) :
    ∃ a0 η : ℝ, 0 ≤ a0 ∧ 0 < η ∧ (∀ t < a0, massAbove y t = massAbove x t) ∧
      (∀ s, a0 ≤ s → s < a0 + η → massAbove x s = massAbove x a0 ∧ massAbove y s = massAbove y a0) ∧
      massAbove x a0 < massAbove y a0 := by
  set S := {t : ℝ | 0 ≤ t ∧ massAbove y t ≠ massAbove x t} with hS
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := J_pos hx hy he hp le_rfl
    rw [setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioi] at h1
    · simp at h1
    · intro t ht
      have : t ∉ S := by rw [h]; simp
      have h2 : massAbove y t = massAbove x t := by
        by_contra h3
        exact this ⟨le_of_lt ht, h3⟩
      simp [h2]
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set a0 := sInf S with ha0
  have ha : 0 ≤ a0 := le_csInf hne fun t ht => ht.1
  have hz : ∀ t < a0, massAbove y t = massAbove x t := by
    intro t ht
    rcases lt_or_ge t 0 with h | h
    · rw [mA_neg hx h, mA_neg hy h]
    · by_contra h3
      exact absurd (csInf_le hbdd (⟨h, h3⟩ : t ∈ S)) (not_le.2 ht)
  obtain ⟨η1, h1, h1'⟩ := mA_right hx a0
  obtain ⟨η2, h2, h2'⟩ := mA_right hy a0
  set η := min η1 η2 with hη
  have hη0 : 0 < η := lt_min h1 h2
  have hc : ∀ s, a0 ≤ s → s < a0 + η → massAbove x s = massAbove x a0 ∧ massAbove y s = massAbove y a0 := by
    intro s hs hs'
    have := min_le_left η1 η2
    have := min_le_right η1 η2
    exact ⟨h1' s hs (by linarith), h2' s hs (by linarith)⟩
  refine ⟨a0, η, ha, hη0, hz, hc, ?_⟩
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h | h
  · have : a0 + η ≤ a0 := by
      apply le_csInf hne
      intro t ht
      by_contra h3
      push Not at h3
      have h4 : a0 ≤ t := csInf_le hbdd ht
      obtain ⟨h5, h6⟩ := hc t h4 h3
      exact ht.2 (by rw [h5, h6, h])
    linarith
  · set m := massAbove x a0 - massAbove y a0 with hm
    have hm0 : 0 < m := by linarith
    set u := Real.log (2 * (1 + m) / m) / η with hu
    have hq : 1 < 2 * (1 + m) / m := by rw [lt_div_iff₀ hm0]; linarith
    have hu0 : 0 < u := div_pos (Real.log_pos hq) hη0
    have hexp : Real.exp (-u * η) = m / (2 * (1 + m)) := by
      have : -u * η = -Real.log (2 * (1 + m) / m) := by rw [hu]; field_simp
      rw [this, Real.exp_neg, Real.exp_log (by linarith), inv_div]
    have hJ := J_pos hx hy he hp hu0.le
    rw [J_from ha hz (Or.inr trivial), integral_Ici_eq_integral_Ioi] at hJ
    have i1 : IntegrableOn (fun t => -m * Real.exp (-u * t)) (Set.Ioi a0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -u < 0) a0).const_mul _
    have i2 : IntegrableOn (fun t => (1 + m) * Real.exp (-u * t)) (Set.Ici (a0+η)) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (by linarith : -u < 0) _).const_mul _
    have i2' : IntegrableOn ((Set.Ici (a0+η)).indicator (fun t => (1 + m) * Real.exp (-u * t))) (Set.Ioi a0) :=
      ((integrable_indicator_iff measurableSet_Ici).2 i2).integrableOn
    have hle : ∫ t in Set.Ioi a0, Real.exp (-u * t) * (massAbove y t - massAbove x t) ≤
        ∫ t in Set.Ioi a0, (-m * Real.exp (-u * t) + (Set.Ici (a0+η)).indicator (fun t => (1 + m) * Real.exp (-u * t)) t) := by
      apply setIntegral_mono_on (exp_mul_int (U_int hx hy) ha hu0.le) (i1.add i2') measurableSet_Ioi
      intro t ht
      have ht' : a0 < t := ht
      simp only [Pi.add_apply]
      by_cases h3 : a0 + η ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Ici.2 h3)]
        have := mA_nonneg hx t
        have := mA_le_one hy t
        nlinarith [Real.exp_pos (-u * t)]
      · rw [Set.indicator_of_notMem (fun h4 => h3 (Set.mem_Ici.1 h4)), add_zero]
        obtain ⟨h5, h6⟩ := hc t ht'.le (not_le.1 h3)
        rw [h5, h6, hm]
        apply le_of_eq; ring
    rw [integral_add i1 i2', setIntegral_indicator measurableSet_Ici, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -u < 0)] at hle
    have e1 : Set.Ioi a0 ∩ Set.Ici (a0 + η) = Set.Ici (a0 + η) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith, h⟩
    rw [e1, integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith : -u < 0),
      mul_add, Real.exp_add, hexp] at hle
    have e2 : -m * (-Real.exp (-u * a0) / -u) + (1 + m) * (-(Real.exp (-u * a0) * (m / (2 * (1 + m)))) / -u)
        = - (Real.exp (-u * a0) * m / (2 * u)) := by
      have : 1 + m ≠ 0 := by positivity
      field_simp; ring
    rw [e2] at hle
    have : 0 < Real.exp (-u * a0) * m / (2 * u) := by positivity
    linarith

lemma tail_sum {x : ℕ → ℝ} (hx : finiteProb x) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    Summable (fun n : ℕ => 1 - massAbove x (a + n * δ)) := by
  rw [← summable_nat_add_iff 1]
  apply summable_of_sum_range_le (c := δ⁻¹ * ∫ t in Set.Ioi (0:ℝ), (1 - massAbove x t))
    (fun n => sub_nonneg.2 (mA_le_one hx _))
  intro K
  have hanti : Antitone (fun s : ℝ => 1 - massAbove x (a + s * δ)) := by
    intro s t hst
    have := mA_mono hx (by nlinarith : a + s * δ ≤ a + t * δ)
    simp only; linarith
  have h1 := (hanti.antitoneOn (Set.Icc (0:ℝ) (0 + K))).sum_le_integral
  have e1 : ∫ s in (0:ℝ)..(0 + K), (1 - massAbove x (a + s * δ)) = δ⁻¹ * ∫ t in a..(a + K * δ), (1 - massAbove x t) := by
    have := intervalIntegral.integral_comp_add_mul (a := 0) (b := (0 + K : ℝ)) (fun t => 1 - massAbove x t) hδ.ne' a
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at this ⊢
    rw [mul_comm (K:ℝ) δ, ← this]
    congr 1; ext s; rw [mul_comm]
  rw [e1] at h1
  have e2 : ∑ i ∈ Finset.range K, (1 - massAbove x (a + ((i + 1 : ℕ):ℝ) * δ)) = ∑ i ∈ Finset.range K, (1 - massAbove x (a + (0 + ((i + 1 : ℕ):ℝ)) * δ)) := by
    simp
  rw [e2]
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le (by nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)])]
  apply setIntegral_mono_set (tail_int hx) (Filter.Eventually.of_forall fun t => sub_nonneg.2 (mA_le_one hx _))
  exact (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha)).eventuallyLE

lemma var_bound' {x : ℕ → ℝ} (hx : finiteProb x) (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun t => massAbove x t - massAbove x (t - δ)) (Set.Ioi a) ∧
    ∫ t in Set.Ioi a, (massAbove x t - massAbove x (t - δ)) ≤ δ := by
  have hp : (fun t : ℝ => t + δ) ⁻¹' (Set.Ioi a) = Set.Ioi (a - δ) := by ext t; simp [sub_lt_iff_lt_add]
  have hmp := measurePreserving_add_right (volume : Measure ℝ) δ
  have hem := measurableEmbedding_addRight δ
  have h1 := hmp.setIntegral_preimage_emb hem (fun t => massAbove x t - massAbove x (t - δ)) (Set.Ioi a)
  have h2 := hmp.integrableOn_comp_preimage hem (f := fun t => massAbove x t - massAbove x (t - δ)) (s := Set.Ioi a)
  rw [hp] at h1 h2
  have e : ((fun t => massAbove x t - massAbove x (t - δ)) ∘ fun t => t + δ) = fun t => massAbove x (t + δ) - massAbove x t := by
    ext t; simp
  rw [e] at h2
  simp only [add_sub_cancel_right] at h1
  obtain ⟨h3, h4⟩ := var_bound hx (a - δ) hδ
  exact ⟨h2.1 h3, by rw [← h1]; exact h4⟩

noncomputable def useq (x y : ℕ → ℝ) (a δ : ℝ) (n : ℕ) : ℝ :=
  massAbove y (a + n * δ) - massAbove x (a + ((n:ℝ) + 1) * δ)

lemma useq_summable {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    Summable (fun n => |useq x y a δ n|) := by
  have h1 := (summable_nat_add_iff 1).2 (tail_sum hx ha hδ)
  have h2 := tail_sum hy ha hδ
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) (h1.add h2)
  have := mA_le_one hy (a + n * δ)
  have := mA_le_one hx (a + ((n:ℝ) + 1) * δ)
  unfold useq
  push_cast
  rw [abs_le]; constructor <;> linarith

lemma useq_neg {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hI : IntegrableOn (fun t : ℝ => t * max 0 (massAbove x t - massAbove y t)) (Set.Ioi 0)) :
    Summable (fun n : ℕ => ((n:ℝ) + 1) * max 0 (-useq x y a δ n)) := by
  set N : ℝ → ℝ := fun t => t * max 0 (massAbove x t - massAbove y t) with hN
  set τ : ℕ → ℝ := fun n => (1 - massAbove x (a + n * δ)) + (1 - massAbove y (a + n * δ)) with hτ
  have hτs : Summable τ := (tail_sum hx ha hδ).add (tail_sum hy ha hδ)
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => by
    have := mA_le_one hy (a + n * δ)
    have := mA_le_one hx (a + n * δ)
    simp only [hτ]; linarith
  have hIn : ∀ s t, 0 ≤ s → s ≤ t → IntervalIntegrable N volume s t := by
    intro s t hs hst
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact hI.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hs))
  have hcell : ∀ n : ℕ, (n:ℝ) * δ * δ * max 0 (-useq x y a δ n) ≤
      (∫ t in (a + (n:ℝ) * δ)..(a + ((n + 1 : ℕ):ℝ) * δ), N t) + δ * δ * (n * (τ n - τ (n+1))) := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hnd : 0 ≤ (n:ℝ) * δ := by positivity
    have hle : a + (n:ℝ) * δ ≤ a + ((n + 1 : ℕ):ℝ) * δ := by push_cast; nlinarith
    have h1 : ∫ t in (a + (n:ℝ) * δ)..(a + ((n + 1 : ℕ):ℝ) * δ), ((n:ℝ) * δ * max 0 (-useq x y a δ n) - n * δ * (τ n - τ (n+1)))
        ≤ ∫ t in (a + (n:ℝ) * δ)..(a + ((n + 1 : ℕ):ℝ) * δ), N t := by
      apply intervalIntegral.integral_mono_on hle (by simp) (hIn _ _ (by positivity) hle)
      intro t ht
      have m1 := mA_mono hx ht.1
      have m2 := mA_mono hy ht.1
      have m3 := mA_mono hx ht.2
      have m4 := mA_mono hy ht.2
      have key : max 0 (-useq x y a δ n) ≤ max 0 (massAbove x t - massAbove y t) + (τ n - τ (n+1)) := by
        have h5 := le_max_left 0 (massAbove x t - massAbove y t)
        have h6 := le_max_right 0 (massAbove x t - massAbove y t)
        simp only [hτ, useq]
        push_cast at m3 m4 ⊢
        apply max_le <;> linarith
      have h7 := mul_le_mul_of_nonneg_left key hnd
      have h8 : (n:ℝ) * δ * max 0 (massAbove x t - massAbove y t) ≤ N t := by
        apply mul_le_mul_of_nonneg_right _ (le_max_left _ _)
        linarith [ht.1]
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    push_cast at h1 ⊢
    nlinarith
  have habel : ∀ K : ℕ, ∑ n ∈ Finset.range K, (n:ℝ) * (τ n - τ (n+1)) = ∑ n ∈ Finset.range K, τ (n+1) - K * τ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring
  have h1 : Summable (fun n : ℕ => (n:ℝ) * δ * δ * max 0 (-useq x y a δ n)) := by
    apply summable_of_sum_range_le (c := (∫ t in Set.Ioi (0:ℝ), N t) + δ * δ * ∑' n, τ (n+1))
    · intro n
      exact mul_nonneg (by positivity) (le_max_left _ _)
    · intro K
      refine (Finset.sum_le_sum fun n _ => hcell n).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, habel]
      apply add_le_add
      · rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => a + (n:ℝ) * δ)]
        · have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
          rw [intervalIntegral.integral_of_le (by simp; positivity)]
          apply setIntegral_mono_set hI
          · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => mul_nonneg (le_of_lt ht) (le_max_left _ _))
          · apply HasSubset.Subset.eventuallyLE
            apply Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi _)
            simpa using ha
        · intro k _
          apply hIn
          · positivity
          · push_cast; nlinarith
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := ((summable_nat_add_iff 1).2 hτs).sum_le_tsum (Finset.range K) (fun i _ => hτ0 (i+1))
        have h3 : 0 ≤ (K:ℝ) * τ K := mul_nonneg (Nat.cast_nonneg K) (hτ0 K)
        linarith
  have h2 := h1.mul_left (δ⁻¹ * δ⁻¹)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (le_max_left _ _)) (fun n => ?_)
    (h2.add (useq_summable hx hy ha hδ))
  have h3 : max 0 (-useq x y a δ n) ≤ |useq x y a δ n| := max_le (abs_nonneg _) (neg_le_abs _)
  have h4 : δ⁻¹ * δ⁻¹ * ((n:ℝ) * δ * δ * max 0 (-useq x y a δ n)) = n * max 0 (-useq x y a δ n) := by field_simp
  rw [h4]; linarith

lemma grid_lower {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) {a δ u : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hu : 0 ≤ u)
    (hJ : 2 * δ < ∫ t in Set.Ioi a, Real.exp (-u * t) * (massAbove y t - massAbove x t)) :
    0 < ∑' n, useq x y a δ n * Real.exp (-u * δ) ^ n := by
  obtain ⟨vx1, vx2⟩ := var_bound hx a hδ.le
  obtain ⟨vy1, vy2⟩ := var_bound' hy a hδ.le
  have vx0 := (var_bound hx 0 hδ.le).1
  have vy0 := (var_bound' hy 0 hδ.le).1
  have iU := exp_mul_int (U_int hx hy) ha hu
  have iV := (exp_mul_int vx0 ha hu).add (exp_mul_int vy0 ha hu)
  have e1 : (fun t => Real.exp (-u * t) * (massAbove y (t - δ) - massAbove x (t + δ))) =
      fun t => Real.exp (-u * t) * (massAbove y t - massAbove x t) - (Real.exp (-u * t) * (massAbove x (t + δ) - massAbove x t) +
        Real.exp (-u * t) * (massAbove y t - massAbove y (t - δ))) := by
    ext t; ring
  have ig : IntegrableOn (fun t => Real.exp (-u * t) * (massAbove y (t - δ) - massAbove x (t + δ))) (Set.Ioi a) := by
    rw [e1]; exact iU.sub iV
  have hgpos : 0 < ∫ t in Set.Ioi a, Real.exp (-u * t) * (massAbove y (t - δ) - massAbove x (t + δ)) := by
    rw [e1]
    have h1 := integral_sub iU iV
    simp only [Pi.add_apply] at h1
    rw [h1, integral_add (exp_mul_int vx0 ha hu) (exp_mul_int vy0 ha hu)]
    have hE : ∀ t ∈ Set.Ioi a, Real.exp (-u * t) ≤ 1 := by
      intro t ht
      have : a < t := ht
      exact Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : ∫ t in Set.Ioi a, Real.exp (-u * t) * (massAbove x (t + δ) - massAbove x t) ≤ ∫ t in Set.Ioi a, (massAbove x (t + δ) - massAbove x t) := by
      apply setIntegral_mono_on (exp_mul_int vx0 ha hu) vx1 measurableSet_Ioi
      intro t ht
      exact mul_le_of_le_one_left (sub_nonneg.2 (mA_mono hx (by linarith))) (hE t ht)
    have h3 : ∫ t in Set.Ioi a, Real.exp (-u * t) * (massAbove y t - massAbove y (t - δ)) ≤ ∫ t in Set.Ioi a, (massAbove y t - massAbove y (t - δ)) := by
      apply setIntegral_mono_on (exp_mul_int vy0 ha hu) vy1 measurableSet_Ioi
      intro t ht
      exact mul_le_of_le_one_left (sub_nonneg.2 (mA_mono hy (by linarith))) (hE t ht)
    linarith
  set κ := ∫ t in a..(a + δ), Real.exp (-u * t) with hκ
  have hκ0 : 0 < κ := by
    apply intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t => Real.exp_pos _)
    linarith
  set w := Real.exp (-u * δ) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hcell : ∀ n : ℕ, ∫ t in (a + (n:ℝ) * δ)..(a + ((n + 1 : ℕ):ℝ) * δ), Real.exp (-u * t) = w ^ n * κ := by
    intro n
    have h1 := intervalIntegral.integral_comp_add_right (a := a) (b := a + δ) (fun t => Real.exp (-u * t)) ((n:ℝ) * δ)
    have h2 : a + ((n + 1 : ℕ):ℝ) * δ = a + δ + n * δ := by push_cast; ring
    rw [h2, ← h1, hκ, ← intervalIntegral.integral_const_mul]
    congr 1; ext t
    rw [hw, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hs : Summable (fun n => useq x y a δ n * w ^ n) := by
    apply Summable.of_norm_bounded (useq_summable hx hy ha hδ)
    intro n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw0.le n)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw0.le hw1)
  have hii : ∀ s t, a ≤ s → s ≤ t → IntervalIntegrable (fun t => Real.exp (-u * t) * (massAbove y (t - δ) - massAbove x (t + δ))) volume s t := by
    intro s t hs hst
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact ig.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hs))
  have hK : ∀ K : ℕ, ∫ t in a..(a + K * δ), Real.exp (-u * t) * (massAbove y (t - δ) - massAbove x (t + δ)) ≤
      κ * ∑ n ∈ Finset.range K, useq x y a δ n * w ^ n := by
    intro K
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => a + (n:ℝ) * δ) (n := K) (μ := volume)
      (f := fun t => Real.exp (-u * t) * (massAbove y (t - δ) - massAbove x (t + δ))) (by
        intro k _
        apply hii
        · have : 0 ≤ (k:ℝ) * δ := by positivity
          show a ≤ a + (k:ℝ) * δ
          linarith
        · push_cast; nlinarith)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h1
    rw [← h1, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    have hle : a + (n:ℝ) * δ ≤ a + ((n + 1 : ℕ):ℝ) * δ := by push_cast; nlinarith
    have h2 : κ * (useq x y a δ n * w ^ n) = ∫ t in (a + (n:ℝ) * δ)..(a + ((n + 1 : ℕ):ℝ) * δ), Real.exp (-u * t) * useq x y a δ n := by
      rw [intervalIntegral.integral_mul_const, hcell]; ring
    rw [h2]
    apply intervalIntegral.integral_mono_on hle
    · apply hii _ _ _ hle
      have : 0 ≤ (n:ℝ) * δ := by positivity
      linarith
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro t ht
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h3 := ht.1
      have h4 := ht.2
      push_cast at h4
      have m1 := mA_mono hy (by linarith : t - δ ≤ a + n * δ)
      have m2 := mA_mono hx (by linarith : a + ((n:ℝ) + 1) * δ ≤ t + δ)
      unfold useq; linarith
  have hlim : Filter.Tendsto (fun K : ℕ => a + (K:ℝ) * δ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  have h5 := le_of_tendsto_of_tendsto' (intervalIntegral_tendsto_integral_Ioi a ig hlim)
    (hs.hasSum.tendsto_sum_nat.const_mul κ) hK
  exact pos_of_mul_pos_right (lt_of_lt_of_le hgpos h5) hκ0.le

lemma grid {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) (he : entropyOf y < entropyOf x)
    (hp : ∀ s : ℝ, 1 < s → (∑' i, x i ^ s) < ∑' i, y i ^ s) :
    ∃ a δ : ℝ, 0 ≤ a ∧ 0 < δ ∧ (∀ t < a, massAbove y t = massAbove x t) ∧
      ∀ w ∈ Set.Icc (0:ℝ) 1, 0 < ∑' n, useq x y a δ n * w ^ n := by
  obtain ⟨a, η, ha, hη, hz, hc, hlt⟩ := first_point hx hy he hp
  set m := massAbove y a - massAbove x a with hm
  have hm0 : 0 < m := by linarith
  set θ := m / (2 * (1 + m)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; linarith
  set T := -Real.log θ * (2 / η) with hT
  have hT0 : 0 ≤ T := by
    have := Real.log_neg hθ0 hθ1
    have : 0 < -Real.log θ := by linarith
    positivity
  have hJc : ContinuousOn (fun u : ℝ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-u * t) * (massAbove y t - massAbove x t)) (Set.Icc 0 T) := by
    apply continuousOn_of_dominated (bound := fun t => ‖massAbove y t - massAbove x t‖)
    · intro u hu
      exact (exp_mul_int (U_int hx hy) le_rfl hu.1).1
    · intro u hu
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht' : 0 < t := ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-u * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
      exact mul_le_of_le_one_left (norm_nonneg _) this
    · exact (U_int hx hy).norm
    · exact Filter.Eventually.of_forall fun t => by fun_prop
  obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hT0) hJc
  have hm1 := J_pos hx hy he hp hu0.1
  set m1 := ∫ t in Set.Ioi (0:ℝ), Real.exp (-u0 * t) * (massAbove y t - massAbove x t) with hm1'
  obtain ⟨k, hk⟩ := exists_nat_gt (η / m1)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  set δ := η / (2 * k) with hδ
  have hδ0 : 0 < δ := by positivity
  have hkδ : k * δ = η / 2 := by rw [hδ]; field_simp
  have h2δ : 2 * δ < m1 := by
    have : 2 * δ = η / k := by rw [hδ]; field_simp
    rw [this, div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hm1] at hk; linarith
  refine ⟨a, δ, ha, hδ0, hz, ?_⟩
  intro w hw
  by_cases hwk : w ^ k ≤ θ
  · have hw1 : w < 1 := by
      rcases hw.2.eq_or_lt with h | h
      · rw [h, one_pow] at hwk; linarith
      · exact h
    have hs : Summable (fun n => useq x y a δ n * w ^ n) := by
      apply Summable.of_norm_bounded (useq_summable hx hy ha hδ0)
      intro n
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hw.1 n)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw.1 hw.2)
    have hgeo := hasSum_geometric_of_lt_one hw.1 hw1
    have hu1 : ∀ n < k, useq x y a δ n = m := by
      intro n hn
      have h1 : ((n:ℝ) + 1) ≤ k := by exact_mod_cast hn
      have h2 : ((n:ℝ) + 1) * δ ≤ η / 2 := by rw [← hkδ]; gcongr
      have h3 : 0 ≤ (n:ℝ) * δ := by positivity
      unfold useq
      rw [(hc (a + n * δ) (by linarith) (by linarith)).2, (hc (a + ((n:ℝ)+1) * δ) (by linarith) (by linarith)).1]
    have hu2 : ∀ n, -1 ≤ useq x y a δ n := by
      intro n
      have := mA_nonneg hy (a + n * δ)
      have := mA_le_one hx (a + ((n:ℝ) + 1) * δ)
      unfold useq; linarith
    have h1 : m * (1 - w)⁻¹ - (1 + m) * (w ^ k * (1 - w)⁻¹) ≤ ∑' n, useq x y a δ n * w ^ n := by
      rw [← hs.sum_add_tsum_nat_add k]
      have e1 : m * (1 - w)⁻¹ = ∑ n ∈ Finset.range k, m * w ^ n + m * (w ^ k * (1 - w)⁻¹) := by
        have h := hgeo.summable.sum_add_tsum_nat_add k
        have h' : ∑' i : ℕ, w ^ (i + k) = w ^ k * (1 - w)⁻¹ := by
          simp_rw [pow_add]
          rw [tsum_mul_right, hgeo.tsum_eq, mul_comm]
        rw [h', hgeo.tsum_eq] at h
        rw [← Finset.mul_sum, ← mul_add, h]
      have e2 : ∑ n ∈ Finset.range k, useq x y a δ n * w ^ n = ∑ n ∈ Finset.range k, m * w ^ n :=
        Finset.sum_congr rfl fun n hn => by rw [hu1 n (Finset.mem_range.1 hn)]
      have e3 : -(w ^ k * (1 - w)⁻¹) ≤ ∑' n, useq x y a δ (n + k) * w ^ (n + k) := by
        have h4 := (hgeo.mul_left (-(w ^ k)))
        have h5 := hasSum_le (fun n => ?_) h4 ((summable_nat_add_iff k).2 hs).hasSum
        · linarith
        · have := mul_le_mul_of_nonneg_right (hu2 (n + k)) (pow_nonneg hw.1 (n+k))
          rw [pow_add] at this ⊢
          linarith
      rw [e1, e2]; linarith
    refine lt_of_lt_of_le ?_ h1
    have h6 : 0 < (1 - w)⁻¹ := inv_pos.2 (by linarith)
    have h7 : (1 + m) * w ^ k ≤ m / 2 := by
      have := mul_le_mul_of_nonneg_left hwk (by positivity : 0 ≤ 1 + m)
      have h8 : (1 + m) * θ = m / 2 := by rw [hθ]; field_simp
      linarith
    have h9 : m * (1 - w)⁻¹ - (1 + m) * (w ^ k * (1 - w)⁻¹) = (m - (1 + m) * w ^ k) * (1 - w)⁻¹ := by ring
    rw [h9]
    exact mul_pos (by linarith) h6
  · push Not at hwk
    have hw0 : 0 < w := by
      rcases hw.1.eq_or_lt with h | h
      · rw [← h, zero_pow hk1.ne'] at hwk; linarith
      · exact h
    set u := -Real.log w / δ with hu
    have hlogw := Real.log_nonpos hw.1 hw.2
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hδ0.le
    have hwe : w = Real.exp (-u * δ) := by
      have : -u * δ = Real.log w := by rw [hu]; field_simp
      rw [this, Real.exp_log hw0]
    have huT : u ≤ T := by
      have h1 := Real.log_lt_log hθ0 hwk
      rw [Real.log_pow] at h1
      have h2 : u * (η / 2) = -(k * Real.log w) := by rw [← hkδ, hu]; field_simp
      rw [hT, mul_div_assoc', le_div_iff₀ hη]
      linarith
    rw [hwe]
    apply grid_lower hx hy ha hδ0 hu0
    rw [← integral_Ici_eq_integral_Ioi, ← J_from ha hz (Or.inr trivial)]
    exact lt_of_lt_of_le h2δ (hmin ⟨hu0, huT⟩)

lemma count_hasSum (m : ℕ → ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hs : Summable fun n => (m n : ℝ) * g n) :
    HasSum (fun p : ℕ × ℕ => if p.2 < m p.1 then g p.1 else 0) (∑' n, (m n : ℝ) * g n) := by
  have hin : ∀ n, HasSum (fun k => if k < m n then g n else 0) ((m n : ℝ) * g n) := by
    intro n
    have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (f := fun k => if k < m n then g n else 0) (s := Finset.range (m n))
      (fun k hk => by rw [Finset.mem_range] at hk; simp [hk])
    have h2 : ∑ k ∈ Finset.range (m n), (if k < m n then g n else 0) = (m n : ℝ) * g n := by
      rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.1 hk))]
      simp
    rwa [h2] at h1
  have hsum : Summable (fun p : ℕ × ℕ => if p.2 < m p.1 then g p.1 else 0) := by
    rw [summable_prod_of_nonneg]
    · refine ⟨fun n => (hin n).summable, ?_⟩
      exact hs.congr fun n => ((hin n).tsum_eq).symm
    · intro p
      simp only [Pi.zero_apply]
      split_ifs
      · exact hg _
      · exact le_rfl
  have h3 := hsum.tsum_prod
  have h4 : ∑' (b : ℕ) (c : ℕ), (if c < m b then g b else 0) = ∑' n, (m n : ℝ) * g n :=
    tsum_congr fun n => (hin n).tsum_eq
  rw [← h4, ← h3]
  exact hsum.hasSum

lemma excess_zero {x c : ℕ → ℝ} (hx : finiteProb x) (hc : finiteProb c) : excess x c 0 = 1 := by
  have h1 : ∀ ij : ℕ × ℕ, max (x ij.1 * c ij.2 - 0) 0 = x ij.1 * c ij.2 := by
    intro ij
    rw [sub_zero, max_eq_left (mul_nonneg (hx.1 _) (hc.1 _))]
  have h2 := hx.2.1.mul hc.2.1 (hx.2.1.summable.mul_of_nonneg hc.2.1.summable hx.1 hc.1)
  rw [excess]
  simp_rw [h1]
  rw [h2.tsum_eq, mul_one]

lemma excess_le_of {x y c : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) (hc : finiteProb c)
    (h : ∀ τ : ℝ, ∑' j, c j * massAbove x (τ + Real.log (c j)) ≤ ∑' j, c j * massAbove y (τ + Real.log (c j))) :
    ∀ p : ℝ, 0 ≤ p → excess x c p ≤ excess y c p := by
  intro p hp
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0, excess_zero hx hc, excess_zero hy hc]
  · have hpe : p = Real.exp (-(-Real.log p)) := by rw [neg_neg, Real.exp_log h0]
    set t := -Real.log p with ht
    have hnn : 0 ≤ excess y c p := tsum_nonneg fun i => le_max_right _ _
    rw [← ENNReal.ofReal_le_ofReal_iff hnn, hpe, excess_rep hx hc, excess_rep hy hc]
    have hrw : ∀ {w : ℕ → ℝ}, finiteProb w → ∑' j, ∫⁻ s in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (c j) * ENNReal.ofReal (massAbove w (t - (s + -Real.log (c j)))))
      = ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (∑' j, c j * massAbove w ((t - s) + Real.log (c j))) := by
      intro w hw
      have hm := (mA_mono hw).measurable
      rw [← lintegral_tsum (fun j => by fun_prop)]
      congr 1; ext s
      rw [ENNReal.tsum_mul_left]
      congr 1
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hc.1 j) (mA_nonneg hw _))]
      · congr 1; ext j
        rw [ENNReal.ofReal_mul (hc.1 j)]
        congr 3; ring
      · exact Summable.of_nonneg_of_le (fun j => mul_nonneg (hc.1 j) (mA_nonneg hw _))
          (fun j => mul_le_of_le_one_right (hc.1 j) (mA_le_one hw _)) hc.2.1.summable
    rw [hrw hx, hrw hy]
    apply lintegral_mono
    intro s
    dsimp only
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h (t - s))) _

lemma sufficiency {x y : ℕ → ℝ} (hx : finiteProb x) (hy : finiteProb y) (he : entropyOf y < entropyOf x)
    (hp : ∀ s : ℝ, 1 < s → (∑' i, x i ^ s) < ∑' i, y i ^ s)
    (hI : IntegrableOn (fun t : ℝ => t * max 0 (massAbove x t - massAbove y t)) (Set.Ioi 0)) :
    ∃ c : ℕ → ℝ, finiteProb c ∧ ∀ p : ℝ, 0 ≤ p → excess x c p ≤ excess y c p := by
  obtain ⟨a, δ, ha, hδ, hz, hpos⟩ := grid hx hy he hp
  obtain ⟨b, hb0, hbpos, hbs, hub⟩ := ps_main (useq x y a δ) (useq_summable hx hy ha hδ) (useq_neg hx hy ha hδ hI) hpos
  have hR : 1 < Real.exp δ := Real.one_lt_exp_iff.2 hδ
  obtain ⟨m, hm0, hms, hum⟩ := round_mult (useq x y a δ) b (Real.exp δ) hR hb0 hbpos hbs hub
  set q := (Real.exp δ)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hD0 : ∀ n, 0 ≤ (m n : ℝ) * q ^ n := fun n => by positivity
  have hDs : Summable (fun n : ℕ => (m n : ℝ) * q ^ n) := by
    refine Summable.of_nonneg_of_le hD0 (fun n => ?_) hms
    have h1 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hD0 n]
  set M := ∑' n, (m n : ℝ) * q ^ n with hM
  have hMpos : 0 < M := by
    apply hDs.tsum_pos hD0 0
    have : (0:ℝ) < m 0 := by exact_mod_cast hm0
    simpa using this
  have hMle : ∀ n, 0 < m n → q ^ n ≤ M := by
    intro n hn
    have h1 := hDs.le_tsum n (fun j _ => hD0 j)
    have h2 : (1:ℝ) ≤ m n := by exact_mod_cast hn
    have h3 : 0 < q ^ n := by positivity
    nlinarith
  set v : ℕ → ℝ := fun n => q ^ n / M with hv
  have hv0 : ∀ n, 0 < v n := fun n => by positivity
  have hlogv : ∀ n, Real.log (v n) = -(n * δ) - Real.log M := by
    intro n
    simp only [hv]
    rw [Real.log_div (by positivity) hMpos.ne', Real.log_pow, hq, Real.log_inv, Real.log_exp]
    ring
  set c' : ℕ × ℕ → ℝ := fun p => if p.2 < m p.1 then v p.1 else 0 with hc'
  set c : ℕ → ℝ := fun k => c' (Nat.pairEquiv.symm k) with hcdef
  -- transfer
  have htrans : ∀ (φ : ℝ → ℝ), φ 0 = 0 → (∀ n, 0 < m n → 0 ≤ φ (v n)) → Summable (fun n => (m n : ℝ) * φ (v n)) →
      HasSum (fun k => φ (c k)) (∑' n, (m n : ℝ) * φ (v n)) := by
    intro φ h0 hφ hs
    set g : ℕ → ℝ := fun n => if 0 < m n then φ (v n) else 0 with hg
    have e1 : ∀ n, (m n : ℝ) * φ (v n) = (m n : ℝ) * g n := by
      intro n
      simp only [hg]
      split_ifs with h
      · rfl
      · have : m n = 0 := by omega
        simp [this]
    have hs' : Summable (fun n => (m n : ℝ) * g n) := hs.congr e1
    have h1 := count_hasSum m g (fun n => by
      simp only [hg]; split_ifs with h
      · exact hφ n h
      · exact le_rfl) hs'
    rw [tsum_congr e1]
    have h2 := (Nat.pairEquiv.symm.hasSum_iff).2 h1
    refine h2.congr_fun ?_
    intro k
    simp only [hcdef, hc', hg, Function.comp]
    by_cases h : (Nat.pairEquiv.symm k).2 < m (Nat.pairEquiv.symm k).1
    · rw [if_pos h, if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg h, h0]
  have hc0 : ∀ k, 0 ≤ c k := by
    intro k
    simp only [hcdef, hc']
    split_ifs
    · exact (hv0 _).le
    · exact le_rfl
  have hc1 : HasSum c 1 := by
    have h1 := htrans id rfl (fun n _ => (hv0 n).le) ((hDs.div_const M).congr fun n => by simp [hv, mul_div_assoc])
    have h2 : ∑' n, (m n : ℝ) * id (v n) = 1 := by
      have : ∀ n, (m n : ℝ) * id (v n) = (m n : ℝ) * q ^ n / M := fun n => by simp [hv, mul_div_assoc]
      rw [tsum_congr this, tsum_div_const, ← hM, div_self hMpos.ne']
    rw [h2] at h1
    exact h1
  have hcH : Summable (fun k => Real.negMulLog (c k)) := by
    refine (htrans Real.negMulLog (by simp) (fun n hn => Real.negMulLog_nonneg (hv0 n).le ?_) ?_).summable
    · rw [div_le_one hMpos]; exact hMle n hn
    · have h1 : Summable (fun n : ℕ => (n:ℝ) * ((m n : ℝ) * q ^ n)) := by
        refine (hms.sub hDs).congr fun n => ?_
        ring
      refine ((h1.mul_left (δ / M)).add (hDs.mul_left (Real.log M / M))).congr fun n => ?_
      rw [Real.negMulLog, hlogv]
      simp only [hv]
      ring
  have hc : finiteProb c := ⟨hc0, hc1, hcH⟩
  refine ⟨c, hc, excess_le_of hx hy hc ?_⟩
  intro τ
  have hw : ∀ {w : ℕ → ℝ}, finiteProb w → Summable (fun n : ℕ => (m n : ℝ) * (v n * massAbove w (τ + Real.log (v n)))) ∧
      ∑' j, c j * massAbove w (τ + Real.log (c j)) = ∑' n : ℕ, (m n : ℝ) * (v n * massAbove w (τ + Real.log (v n))) := by
    intro w hw
    have hs : Summable (fun n : ℕ => (m n : ℝ) * (v n * massAbove w (τ + Real.log (v n)))) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hv0 n).le (mA_nonneg hw _)))
        (fun n => ?_) (hDs.div_const M)
      have h1 : v n * massAbove w (τ + Real.log (v n)) ≤ v n := mul_le_of_le_one_right (hv0 n).le (mA_le_one hw _)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (m n) : (0:ℝ) ≤ m n)
      refine h2.trans (le_of_eq ?_)
      simp only [hv]; ring
    exact ⟨hs, (htrans (fun z => z * massAbove w (τ + Real.log z)) (by simp) (fun n _ => mul_nonneg (hv0 n).le (mA_nonneg hw _)) hs).tsum_eq⟩
  obtain ⟨sx, ex⟩ := hw hx
  obtain ⟨sy, ey⟩ := hw hy
  rw [ex, ey, ← sub_nonneg, ← sy.tsum_sub sx]
  set σ := τ - Real.log M with hσ
  have hterm : ∀ n : ℕ, (m n : ℝ) * (v n * massAbove y (τ + Real.log (v n))) - (m n : ℝ) * (v n * massAbove x (τ + Real.log (v n)))
      = ((m n : ℝ) * q ^ n * (massAbove y (σ - n * δ) - massAbove x (σ - n * δ))) / M := by
    intro n
    have : τ + Real.log (v n) = σ - n * δ := by rw [hlogv, hσ]; ring
    rw [this]; simp only [hv]; ring
  rw [tsum_congr hterm, tsum_div_const]
  apply div_nonneg _ hMpos.le
  rcases lt_or_ge σ a with hlt | hge
  · apply le_of_eq
    symm
    have : ∀ n : ℕ, (m n : ℝ) * q ^ n * (massAbove y (σ - n * δ) - massAbove x (σ - n * δ)) = 0 := by
      intro n
      have h1 : 0 ≤ (n:ℝ) * δ := by positivity
      rw [hz _ (by linarith : σ - n * δ < a), sub_self, mul_zero]
    rw [tsum_congr this, tsum_zero]
  · set k := ⌊(σ - a) / δ⌋₊ with hk
    have k1 : (k:ℝ) * δ ≤ σ - a := by
      rw [← le_div_iff₀ hδ]; exact Nat.floor_le (div_nonneg (by linarith) hδ.le)
    have k2 : σ - a < ((k:ℝ) + 1) * δ := by
      rw [← div_lt_iff₀ hδ]; exact Nat.lt_floor_add_one _
    rw [tsum_eq_sum (s := Finset.range k.succ)]
    · have h1 := hum k
      rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
      refine h1.trans (Finset.sum_le_sum fun n hn => ?_)
      rw [Finset.mem_range] at hn
      simp only [Prod.swap_prod_mk]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hD0 n)
      have h3 : ((k - n : ℕ):ℝ) = k - n := Nat.cast_sub (by omega)
      unfold useq
      rw [h3]
      have m1 := mA_mono hy (by linarith : a + ((k:ℝ) - n) * δ ≤ σ - n * δ)
      have m2 := mA_mono hx (by linarith : σ - n * δ ≤ a + ((k:ℝ) - n + 1) * δ)
      linarith
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have h1 : (k:ℝ) + 1 ≤ n := by exact_mod_cast hn
      have h2 : ((k:ℝ) + 1) * δ ≤ n * δ := by gcongr
      rw [hz _ (by linarith : σ - n * δ < a), sub_self, mul_zero]

end Prove2MeCatalystEntropy.Proof_criterion

open Prove2MeCatalystEntropy.Proof_criterion

theorem Prove2MeCatalystEntropy.criterion (x y : ℕ → ℝ) (hx : finiteProb x) (hy : finiteProb y)
    (he : entropyOf y < entropyOf x)
    (hp : ∀ s : ℝ, 1 < s → (∑' i, x i ^ s) < ∑' i, y i ^ s) :
    (∃ c : ℕ → ℝ, finiteProb c ∧ ∀ p : ℝ, 0 ≤ p → excess x c p ≤ excess y c p) ↔
      IntegrableOn (fun t : ℝ => t * max 0 (massAbove x t - massAbove y t)) (Set.Ioi 0) := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact necessity hx hy hc h
  · exact sufficiency hx hy he hp
